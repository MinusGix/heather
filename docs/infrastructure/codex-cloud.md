# Codex Cloud Reference (`heather`)

Quick reference for launching, monitoring, reviewing, and taking over **Codex Cloud** runs for Heather (`codex-cli 0.179.0`).

- **Host binary:** `/home/minus/.local/state/nix/profile/bin/codex`
- **Heather Cloud `--env` ID:** `e73a2867-a264-4794-a2e0-d25300d23cc2~asenvcfg_cc3451a922d0819192d578beb0ececbb`
- **Default config (`~/.codex/config.toml`):** `model = "gpt-6.3-astra"`, `model_reasoning_effort = "high"` (override with `-c model_reasoning_effort=medium` for smaller focused tasks).

## Common Commands

- **Launch a cloud task** (non-interactive, JSONL event log + final message):
  ```bash
  mkdir -p target/codex-logs
  codex exec --cloud \
    --env e73a2867-a264-4794-a2e0-d25300d23cc2~asenvcfg_cc3451a922d0819192d578beb0ececbb \
    -m gpt-6.3-astra \
    --json -o target/codex-logs/<name>.last.md \
    - < <brief-file> \
    > target/codex-logs/<name>.jsonl
  ```
  *(Note: `--cloud` rejects local `-c model_reasoning_effort=...` overrides — use the cloud/model default, or pass `-c` only on local `codex exec` runs.)*
- **Browse / take over sessions interactively:**
  ```bash
  codex agents
  ```
- **Resume / follow up on a session by ID:**
  ```bash
  codex exec resume <SESSION_ID> "<follow-up>"
  codex queue --thread <SESSION_ID> --message "<note>" --resume
  ```
- **Fork an exploration without disturbing the main thread:**
  ```bash
  codex exec fork <SESSION_ID> "<prompt>"
  ```
- **Independent review (use proportionally to complexity/risk — not needed for every small edit):**
  Launch a **fresh** `codex exec --cloud` instance against the pushed non-master branch to audit soundness, accidental complexity, and scaling without author bias.

## Notes
- Cloud tasks clone from GitHub (`origin`), so push any base specs/commits before launching.
- Have workers push to non-master branches so outputs are inspectable, mergeable, and easy to hand off across coordinators or sessions.
- Active `K1` lane ledger and briefs live in [k1-lanes.md](../kernel/k1-lanes.md).
