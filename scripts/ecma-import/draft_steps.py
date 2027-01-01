"""Point from each draft step to the generated definition that implements it."""
import json
from pathlib import Path
import re

from source import clauses, numbered
from structured import require


def address(path):
    return ".".join(map(str, path))


def index(text, snapshot, revision, origins, original, edits, generated, target):
    sections = clauses(text, origins)
    lines = text.splitlines()
    rules = []
    for rule in original:
        offset = origins[rule.clause] - (1 + text.count("\n", 0, text.index(sections[rule.clause])))
        file, namespace, targets = target(rule)
        code = generated[file].splitlines()
        steps = []
        for i, (path, raw) in enumerate(numbered(rule)):
            n = rule.line(i)
            require(lines[n - 1].endswith(raw), f"{rule.label} {path}: wrong source line")
            start = 1 + len(lines[n - 1]) - len(raw)
            prefix = max((p for p in targets if p == path[:len(p)]), key=len)
            name = targets[prefix]
            line, = [k for k, s in enumerate(code, 1) if re.match(rf"    fn {name}\b", s)]
            step = {"path": path, "line": n, "upstream": n + offset,
                    "columns": (start, start + len(raw)), "text": raw,
                    "generated": {"file": file.name, "line": line, "name": f"{namespace}::{name}"}}
            if fix := edits.get((rule.key, i)):
                step.update(corrected=fix.after, reason=fix.reason)
            steps.append(step)
        rules.append({"name": rule.name, "clause": rule.clause, "production": rule.production,
                      "header": rule.header, "steps": steps})
    return {"revision": revision, "source": snapshot.name, "rules": rules}


def explain(index, name=None):
    lines = []
    for rule in index["rules"]:
        if name is not None and name != rule["name"]:
            continue
        lines.append(f"{rule['name']} from tc39/ecma262@{index['revision']}")
        if "signature" in rule:
            change = rule["signature"]
            lines.extend([f"  {rule['header']}", f"  + {change['after']}", f"    {change['reason']}"])
        for step in rule["steps"]:
            pos = f"{index['source']}:{step['line']}  spec.html:{step['upstream']}"
            lines.append(f"{pos}  {address(step['path'])}  {step['text'].strip()[3:]}")
            if "corrected" in step:
                lines.extend([f"  + {step['corrected'].strip()[3:]}", f"    {step['reason']}"])
            out = step["generated"]
            lines.append(f"  {out['file']}:{out['line']}  {out['name']}")
    require(lines, f"unknown operation {name}")
    return "\n".join(lines)


def arguments(parser):
    parser.add_argument("--draft", type=Path, help="spec.html at the draft pin")
    parser.add_argument("--write", action="store_true")
    report = parser.add_mutually_exclusive_group()
    report.add_argument("--show", nargs="?", const="", metavar="RULE",
                        help="follow one operation or all numbered steps to their definitions")
    report.add_argument("--source-map", action="store_true", help="print the step index as JSON")


def check_locations(raw, index):
    if raw is not None:
        lines = raw.decode().splitlines()
        for rule in index["rules"]:
            for step in rule["steps"]:
                require(lines[step["upstream"] - 1].endswith(step["text"]), "wrong spec.html location")


def report(args, raw, snapshot, text, generated, index, summary):
    check_locations(raw, index)
    trace = explain(index, args.show or None) if args.show is not None else None
    for path, contents in {snapshot: text, **generated}.items():
        if args.write:
            path.write_text(contents, encoding="utf-8")
        else:
            require(path.read_bytes() == contents.encode(), f"{path.name} is stale, review and regenerate with --write")
    if trace:
        print(trace)
    elif args.source_map:
        print(json.dumps(index, ensure_ascii=False, indent=2))
    else:
        print(summary)
