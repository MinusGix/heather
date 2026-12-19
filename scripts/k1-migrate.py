#!/usr/bin/env python3
"""Read-only legacy Heather surface scan, or convert one file to K1 syntax."""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
import re
import sys

# Keep offsets and newlines stable. A literal remains an opaque expression token.
TRIVIA = re.compile(
    r"//[^\n]*|/\*.*?(?:\*/|\Z)"
    r'|"(?:\\[^\n]|[^"\\\n])*(?:"|(?=\n|\Z))'
    r"|'(?:\\[^\n]|[^'\\\n])*(?:'|(?=\n|\Z))", re.S)
WORDS = """let have record inductive while for mut mutual calc by class instance
    codata owned runtime generate register designation datarepr partial meta
    section evidence spec rule laid interface def export priv require within
    decreasing rewrite omega linarith""".split()
EVENT = re.compile(r"(?<![\w.])\b(?:" + "|".join(WORDS) + r")\b|<-|←")
PUNCT = re.compile(r":=|==|=>|!=|<=|>=|<-|←|[(){}\[\]⟨⟩;=<>]")
CLOSE = dict(zip("([{⟨", ")]}⟩"))
NAME = re.compile(r"\s*([^\W\d]\w*)")
HEADER = re.compile(r"\s*(\w+)\s*(?:<[^;{}]*?>\s*)?(?:\([^;{}]*\)\s*)?\{")
# Several contextual keywords are common parameter and field names.
CONTEXT = {w: re.compile(r"\s*" + pattern) for w, pattern in {
    "have": r"\w+\s*(?::|=(?!>)|<-|←)",
    "let": r"[\w({⟨]",
    "by": r"[\w{]",
    "within": r"\w+(?:::\w+)*\s*(?:for\b|\{)",
    "record": r"\w+",
    "owned": r"fn\b",
    "partial": r"fn\b",
    "runtime": r"fn\b|\(",
    "meta": r"fn\b",
    "spec": r"fn\b",
    "rule": r"theorem\b",
    "evidence": r"theorem\b",
    "register": r"def\b",
    "laid": r"(?:\([^;{}]*\)\s*)?record\b",
    "class": r"\w+",
    "instance": r"[\w<(]",
    "def": r"\w+",
    "generate": r"\w+",
    "for": r"[^;{}]*?\bin\b",
}.items()}
IMPORT = re.compile(r"\bimport\s+([\w:]+)")


def mask(match):
    s = match[0]
    if s.startswith("/"):
        return re.sub(r"[^\n]", " ", s)
    return "#" * len(s)


def binding(code, start):
    """Find the annotation-level delimiter, ignoring named args and equalities."""
    stack = []
    first_eq = None
    for token in PUNCT.finditer(code, start):
        t = token[0]
        # Tight F<A> application, as opposed to an infix comparison.
        if (t == "<" and code[token.start()-1].isalnum()
                and code[token.end():token.end()+1].isalnum()):
            stack.append(">")
        elif t == ">" and stack and stack[-1] == ">":
            stack.pop()
        elif t in CLOSE:
            stack.append(CLOSE[t])
        elif t in ")]}⟩":
            if not stack or stack.pop() != t:
                break
        elif not stack and t == "=":
            # Already converted annotations may use unparenthesized equality
            # before an explicit :=. Never rewrite that equality.
            if first_eq is None:
                first_eq = token
                if ":" not in code[start:token.start()]:
                    return token
        elif t == ";" and ">" in stack:
            break
        elif not stack and t in (":=", ";", "<-", "←"):
            return token if t == ":=" else first_eq or token
    return first_eq


def nested(code, header):
    # Track type applications inside constructor arguments. Direct Tree<A>
    # fields and the return type of a constructor are ordinary recursion.
    stack = []
    for tok in re.finditer(r"\w+|[<>(){}]", code[header.end():]):
        t = tok[0]
        if t == "inductive":
            yield header.end() + tok.start()
        if t in ("}", "{"):
            break
        if t == header[1] and ("<" in stack or len(stack) > 1):
            yield header.end() + tok.start()
        if t in "(<":
            stack.append(t)
        elif t in ")>" and stack:
            stack.pop()


def convert(source):
    # Theorem expression and block forms, binders and equality already match.
    code = TRIVIA.sub(mask, source)
    edits = []
    hits = defaultdict(set)
    tactic_pos = -1
    last = 0
    line = 1
    for event in EVENT.finditer(code):
        i, end = event.span()
        word = event[0]
        line += code.count("\n", last, i)
        last = i
        if code[max(0, i-2):i] == "::" or code.startswith("::", end):
            continue
        if i == tactic_pos:
            continue
        if word in ("omega", "linarith"):
            if re.search(r"\b(?:import|fn|theorem|def)\s+$", code[max(0, i-80):i]):
                continue
        if word in CONTEXT and not CONTEXT[word].match(code, end):
            continue
        if word in ("let", "have"):
            sep = binding(code, end)
            if sep and sep[0] in ("=", ":=", "<-", "←"):
                if sep[0] == "=":
                    j = sep.start()
                    before = "" if source[j-1].isspace() else " "
                    after = "" if source[j+1:j+2].isspace() else " "
                    edits.append((j, j+1, before + ":=" + after))
                continue
            word = "unresolved " + word
        elif word in ("record", "inductive"):
            header = HEADER.match(code, end)
            if word == "inductive":
                if header:
                    for pos in nested(code, header):
                        hits["nested inductive"].add(line + code.count("\n", i, pos))
                continue
            if header and not re.search(r"\bextends\b", header[0]):
                close = code.find("}", header.end())
                fields = code[header.end():close]
                simple = not fields.strip() or re.match(r"\s*\w+(?:\s*,\s*\w+)*\s*:", fields)
                complex_field = re.search(r"[{|]|:=|\b(?:constructor|inductive|record|where)\b", fields)
                if close >= 0 and simple and not complex_field:
                    edits.append((i, end, "struct"))
                    continue
            word = "complex record"
        elif word == "by":
            tactic = NAME.match(code, end)
            if tactic:
                tactic_pos = tactic.start(1)
                word += " " + tactic[1]
        elif word in ("<-", "←"):
            word = "monadic bind"
        hits[word].add(line)

    pieces = []
    cursor = 0
    for start, end, replacement in sorted(edits):
        if start >= cursor:
            pieces.extend((source[cursor:start], replacement))
            cursor = end
    pieces.append(source[cursor:])
    return "".join(pieces), hits, set(IMPORT.findall(code))


def scan(root):
    for path in sorted(root.rglob("*.hthr")):
        source = path.read_bytes().decode()
        output, hits, imports = convert(source)
        yield path, len(source.splitlines()), hits, imports, output != source


def stats(rows):
    files = Counter()
    lines = Counter()
    for _, _, hits, _, _ in rows:
        files.update(hits.keys())
        lines.update({k: len(v) for k, v in hits.items()})
    return sorted(files, key=lambda k: (-files[k], -lines[k], k)), files, lines


def report(root, rows):
    print("| Scope | Files | Lines | Changed | Clean | Yield | Leading blockers (files) |")
    print("|---|---:|---:|---:|---:|---:|---|")
    groups = defaultdict(list)
    for row in rows:
        groups[row[0].relative_to(root).parts[0]].append(row)
    for group, subset in sorted(groups.items()) + [("Total", rows)]:
        keys, files, _ = stats(subset)
        top = ", ".join(f"{k} ({files[k]})" for k in keys[:3])
        clean = sum(not r[2] for r in subset)
        print(f"| {group} | {len(subset)} | {sum(r[1] for r in subset)} | "
              f"{sum(r[4] for r in subset)} | {clean} | {clean/len(subset):.1%} | {top} |")
    print("\n| Construct | Files | Lines |\n|---|---:|---:|")
    keys, files, lines = stats(rows)
    for key in keys[:20]:
        print(f"| `{key}` | {files[key]} | {lines[key]} |")


def diagnostics(path, hits):
    for line, key in sorted((n, k) for k in hits for n in hits[k]):
        print(f"{path}:{line}: {key}", file=sys.stderr)


def self_test():
    unchanged = [
        "fn f<A>({x: A}, a, b: Nat) -> A { x }",
        "theorem same(a: Nat): a = a = refl;",
        "have h: a = b := proof;",
        "let f := λ have b => have;",
        "theorem same(a: Nat): a = a { refl }",
        'let s := "by omega // let x = 2; \\"record\\""; // while',
        "/* calc\nrecord R { x: T } */ let c := '=';",
        "import tactic for tactics; fn g(have: T, by: Nat) { have }",
    ]
    cases = [
        ("record Choice { A, B }", "record Choice { A, B }"),
        ("have h: Eq<x = y> = pf;", "have h: Eq<x = y> := pf;"),
        ("let x=1;", "let x := 1;"),
        ("have h: (a = b) = pf;", "have h: (a = b) := pf;"),
        ("have h = by simp;", "have h := by simp;"),
        ("let x: F(a := b) = a = b;", "let x: F(a := b) := a = b;"),
        ("record R<A> { x: A }", "struct R<A> { x: A }"),
        ("theorem t(): T { have h: T = { let x = y; x }; h }",
         "theorem t(): T { have h: T := { let x := y; x }; h }"),
    ]
    for source in unchanged:
        assert convert(source)[:2] == (source, {}), source
    for source, expected in cases:
        assert convert(source)[0] == expected, source
        assert convert(expected)[0] == expected, expected
    tactics = "omega linarith rw simp bv_decide grind".split()
    sample = ('// by simp\n"mutual" /* while */\nwhile mut mut\nfor x in xs {}\n'
              'inductive Tree { Node(xs: List<Tree>) }\nmutual { calc {} }\n'
              'record R extends Base { x: T }\n' + "; ".join("by " + t for t in tactics))
    expected = {"while": {3}, "mut": {3}, "for": {4}, "nested inductive": {5},
                "mutual": {6}, "calc": {6}, "complex record": {7}}
    expected.update({"by " + t: {8} for t in tactics})
    assert convert(sample)[1] == expected
    print("self-test passed")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--input", type=Path)
    mode.add_argument("--scan", type=Path)
    mode.add_argument("--self-test", action="store_true")
    p.add_argument("--out", type=Path)
    p.add_argument("--report", action="store_true", help="summarize scan instead of listing locations")
    args = p.parse_args()
    if (args.out and not args.input) or (args.report and not args.scan):
        p.error("--out requires --input and --report requires --scan")
    if args.self_test:
        self_test()
    elif args.input:
        output, hits, _ = convert(args.input.read_bytes().decode())
        diagnostics(args.input, hits)
        if args.out:
            if args.out.exists() and args.out.samefile(args.input):
                p.error("refusing to overwrite input")
            args.out.write_bytes(output.encode())
        else:
            sys.stdout.write(output)
    else:
        rows = list(scan(args.scan))
        if not rows:
            p.error("no .hthr files found")
        if args.report:
            report(args.scan, rows)
        else:
            for path, _, hits, _, _ in rows:
                diagnostics(path, hits)


if __name__ == "__main__":
    main()
