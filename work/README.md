# Core queue

Start with `scripts/issue queue`. Pick up a named conversation with
`scripts/issue resume native-way-down`. A fresh chat can use the same name.
The [agent policy](../docs/agent-policy.md#keeping-a-round-connected-to-use) explains how to choose work.

## How to keep it small

- **Now** is what Minus wants pursued. **Next** holds ordered successors.
  **Inbox** collects substantial requests and proposals awaiting a priority
  decision. **Parked** records a deliberate pause and the event that would
  justify resuming. **Done** keeps the evidence and dependencies available.
- Minus chooses priorities. Apply explicit directions from chat to
  [queue.toml](queue.toml). Move the ID between arrays, preserving the order
  of everything else. Under `[inbox]`, each named area lists its cards in
  reading order. An ID belongs in just one list. A new note with no entry
  appears under **New proposals**, so an agent can still capture a request
  in one file. Never treat a proposal as an instruction to start. On
  verified completion, move the ID to Done and leave the next priority
  decision visible.
- Minus wants a usable v0.1 with examples people can try ahead of longer-term
  ideas like ML. Put release proposals under **Heather v0.1** and say what a
  new user will be able to do. Keep the implementation details in the handoff.
- One workstream per independently useful outcome. Keep the name through
  chat changes. Rewrite the current handoff in place, aiming for one screen.
  Put round history in the linked issue. Keep private chat content out of
  the repo. The viewer and exported snapshot expose these notes.
- Link a real customer or a check. For example, a polymorphic ring should
  work through typed bindings in a caller. Count the manual work left for
  someone adding another instantiation. A generalization should help that
  second case. Track unresolved design or documentation gaps where the
  next person will look for them.

## Note format

Create `work/<short-kebab-name>.md` with the tracker's one-line frontmatter.
The filename is the stable ID. A minimal Inbox note looks like this.

```markdown
---
title: Run the scanner through a real parser
reviewed: 2026-12-16
milestone: self-lexer
needs: [shared-lowering]
---
## Done when
Heather can use its own scanner to parse a library file and get the same tokens as the Rust scanner.

## Resume
Trace the parser entry point and check [[self-lexer-linked]] for remaining callers.
```

`milestone` and `needs` are optional lists. A prerequisite points to another
workstream. Reserve it for a real dependency. The viewer derives the reverse
links. Ordinary `[[issue-links]]` provide context and evidence.

Write the overview for Minus. What can I do now? What still gets in the
way? Give one concrete example of a success or failure. A ring buffer
that refuses a fifth push without overwriting anything says more than
a list of test paths. Write the title and the sections below in everyday
language, keeping Heather names where they help.

The viewer folds **Resume** and **Handoff** under **Agent handoff**.
Put file paths, issue references, commands, specialized terminology and
open implementation questions there. `scripts/issue resume <id>` and
**Copy handoff** include the overview and all the technical detail.
Use these level-two headings, each with content.

- **Done when** states what the user or downstream caller can do.
- **Resume** gives the next concrete experiment, including where to return
  from a detour. Required until Done.
- **Handoff** keeps any further technical details the next agent will need.
- **Evidence** and **Remaining** are required in Now and Done. Say what
  worked, what is still manual, and what failed or remains untested.
  Say so explicitly if there is no evidence yet.
- **Decision** names a choice for Minus. Remove it once settled and keep
  the decision in the owning doc or issue.
- **Migration** uses Markdown task boxes for cutover, consumers, cleanup
  and regression coverage. Done requires all listed steps checked.
- **Revisit** names the trigger for resuming a parked outcome.

Use additional headings for context as needed. Set `reviewed` when the
handoff has actually been checked against the code or supporting evidence.

## Reading and review

- `scripts/issue queue --review` surfaces decisions, unfinished migrations,
  waiting work, issues dated after the handoff and Now entries unreviewed
  for seven days. These are prompts for judgment. The command never changes
  priority. `--all` includes the notes in full. `--json` gives structured data.
- `scripts/issue queue --check` checks just the queue. `scripts/issue check`
  also checks all issue files. Use Python 3.11 or later.
- `scripts/issue serve --port 8766` serves the working tree at
  [localhost](http://127.0.0.1:8766/). Click an Inbox area to expand or
  fold its cards. **Review** counts only cards with flags. **Paths** traces the prerequisites
  for a selected outcome. **Areas** shows all roadmap milestones. **Graph**
  explores issue references. Search issues with `ms:nh-ownership` to match
  an exact milestone. To share a view, copy the URL on a shared host.
- `scripts/issue export <dir>` produces the same read-only viewer for a
  static HTTP host. It includes issue bodies, notes and the current checkout's
  uncommitted changes. Publishing is a separate decision.
- For Dot or anyone reading a commit without the checkout,
  `scripts/plan-digest --ref HEAD --out /tmp/heather-plan` writes
  `digest.md` with the short queue at the top and `queue.md` with the full
  handoffs. The shared refresh uses `origin/master` by default. Check the
  revision at the top before relying on it.
