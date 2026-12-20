#!/usr/bin/env python3
"""Scan legacy Heather, or convert and optionally K1-check one file."""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
import re
import subprocess
import sys
import tempfile

# Keep offsets and newlines stable. A literal remains an opaque expression token.
TRIVIA = re.compile(
    r"//[^\n]*|/\*.*?(?:\*/|\Z)"
    r'|"(?:\\[^\n]|[^"\\\n])*(?:"|(?=\n|\Z))'
    r"|(?<![\w'])b'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F]{1,6}\}|[^\n])|[^'\\\n])'"
    r"|(?<![\w'])'(?:\\[^\n]|[^'\\\n])*(?:'|(?=\n|\Z))", re.S)
WORDS = """let have record inductive while for mut mutual calc by class instance
    codata owned runtime generate register designation datarepr partial meta
    section evidence spec rule laid interface def export priv require within
    decreasing rewrite omega linarith""".split()
EVENT = re.compile(r"(?<![\w.])\b(?:" + "|".join(WORDS) + r")\b|<-|←")
PUNCT = re.compile(r":=|==|=>|!=|<=|>=|<-|←|[(){}\[\]⟨⟩;=<>]")
CLOSE = dict(zip("([{⟨", ")]}⟩"))
NAME = re.compile(r"\s*([^\W\d]\w*)")
INDUCTIVE_HEADER = re.compile(r"\s*(\w+)\s*(?:<[^;{}]*?>\s*)?(?:\([^;{}]*\)\s*)?\{")
HEADER = re.compile(r"\s*(\w+)\s*(?:<[^;{}]*?>\s*)?(\(|\{)")
BODY = re.compile(r"\s*\{")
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


def record_body(code, header):
    if header[2] == "{":
        return header.end()
    depth = 1
    for tok in PUNCT.finditer(code, header.end()):
        if tok[0] in ";{}":
            break
        if tok[0] == "(":
            depth += 1
        elif tok[0] == ")":
            depth -= 1
            if not depth:
                body = BODY.match(code, tok.end())
                return body.end() if body else None


def simple_fields(fields):
    if fields.strip() and not re.match(r"\s*\w+(?:\s*,\s*\w+)*\s*:", fields):
        return False
    # Named arguments inside field types are not field defaults.
    depth = 0
    for token in re.finditer(r"[(){|]|:=|\b(?:constructor|inductive|record|where)\b", fields):
        if token[0] == "(":
            depth += 1
        elif token[0] == ")" and depth:
            depth -= 1
        elif token[0] != ":=" or not depth:
            return False
    return depth == 0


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


def refl_bindings(code):
    # A lambda can bind the name of the reflexivity proof. Keep uses in
    # its body up to the enclosing argument, statement or group boundary.
    inferred = r"λ\s*(?:\w+\s+)*refl\b(?:\s+\w+)*\s*=>"
    # Include the normalized spelling on subsequent conversion passes.
    typed = r"λ\s*\(\s*refl\s*:[^;]*?\)\s*=>|\|\s*refl\s*:[^|;]*\|"
    # Only treat a tight application with a closer as a generic group.
    generic = re.compile(r"(?<=\w)<(?=[^;{}]*>)")
    tokens = re.compile(r"->|=>|[(){}\[\]⟨⟩<>,;]")
    for m in re.finditer(inferred + "|" + typed, code):
        stack = []
        for tok in tokens.finditer(code, m.end()):
            t = tok[0]
            if t in CLOSE:
                stack.append(CLOSE[t])
            elif t == "<" and generic.match(code, tok.start()):
                stack.append(">")
            elif stack and t == stack[-1]:
                stack.pop()
            elif not stack and (t in CLOSE.values() or t in (",", ";")):
                yield m.start(), tok.start()
                break
        else:
            yield m.start(), len(code)


def surface_edits(source, code, proofs, is_bound):
    """Use masked offsets, removing only tokens and literal horizontal spaces."""
    for m in re.finditer(r"(?<![\w.:'?])refl\b(?!['(])", code):
        if is_bound(m.start()):
            continue
        if re.search(r"\b(?:fn|theorem|let|have|def)\s+$", code[max(0, m.start()-80):m.start()]):
            continue
        if not re.match(r"\s*:", code[m.end():m.end()+32]):
            yield m.start(), m.end(), "Refl()"
    for m in re.finditer(r"\bself(?=\s+\w+(?:\s*,\s*\w+)*\s*:)", code):
        yield m.start(), m.end() + int(source[m.end()] == " "), ""

    # CCApart::watch ends in a Boolean choice. K1 accepts statement if,
    # but a value-producing tail needs match. Keep both arms to simple
    # names/calls, and edit only punctuation so comments survive.
    value = r"\w+(?:\.\w+)*(?:\(\s*(?:\w+(?:\s*,\s*\w+)*)?\s*\))?"
    choice = (r"(?<=[{;])\s*(if)\s+\w+\.same\(\s*\w+\s*\)\s*({)\s*"
              + value + r"\s*(})\s*(else)\s*({)\s*" + value + r"\s*}(?=\s*})")
    for m in re.finditer(choice, code):
        for i, token in enumerate(("match", "{ True =>", ",", "False", "=>"), 1):
            yield m.start(i), m.end(i), token

    # Inferred binders already parse. Normalize the single typed form.
    for m in re.finditer(r"λ\s*(\()\s*\w+\s*:[^(){};|]+?(\))\s*(=>)", code):
        yield m.start(), m.start()+1 + int(source[m.start()+1] == " "), ""
        yield m.start(1), m.end(1), "|"
        yield m.start(2), m.end(2), "|"
        yield m.start(3) - int(source[m.start(3)-1] == " "), m.end(3), ""

    # Wrap a qualified declaration in a namespace, keeping references intact.
    # Walk balanced groups so implicit parameters and inner matches don't
    # terminate the declaration.
    header = r"(?m)^(fn|theorem)\s+(\w+)(::)(\w+)\b(?!::)"
    tokens = re.compile(PUNCT.pattern + r"|(?<![.\w])(?<!::)match\b")
    for m in re.finditer(header, code):
        stack = []
        matches = 0
        for tok in tokens.finditer(code, m.end()):
            t = tok[0]
            if not stack and t == "match":
                matches += 1
            if t in CLOSE:
                stack.append(CLOSE[t])
            elif t in CLOSE.values():
                if not stack or stack.pop() != t:
                    break
            # A match in the goal ends before the proof block.
            if not stack and t == "}" and matches:
                matches -= 1
                continue
            # An implicit Pi binder is followed by the rest of the type.
            if not stack and t == "}" and re.match(r"\s*(?:->|→)", code[tok.end():]):
                continue
            if not stack and t in ("}", ";"):
                yield m.start(1), m.end(1), "namespace"
                yield m.start(3), m.end(3), " { " + m[1] + " "
                yield tok.end(), tok.end(), " }"
                break

    # Simple theorem statements only. In a call, x = y may be a named
    # argument, so don't globally replace == in expression position.
    simple = (r"\btheorem\s+(?:\w+::)?\w+(?:<[\w, ]+>)?(?:\([^();{}]*\))?\s*:\s*"
              r"\w+(?:\s*(==|=)\s*\w+)?\s*(=(?![=>]))\s*"
              r"\w+(?:\([^;{}]*\))?\s*(;)")
    for m in re.finditer(simple, code):
        rhs = NAME.match(code, m.end(2))
        if rhs and rhs[1] == "omega" and rhs.start(1) not in proofs:
            continue
        if m[1] == "==":
            yield m.start(1), m.end(1), "="
        yield m.start(2), m.end(2), "{"
        yield m.start(3), m.end(3), " }"


# Recognize only complete omega proof terms,
# tracking delimiter depth so a parameter, named argument or nested value
# block cannot inherit the enclosing theorem's proof position.
PROOF_TOKEN = re.compile(r"::|" + PUNCT.pattern + r"|\w+|\S")
OMEGA_DECL = re.compile(
    r"\b(?:const|axiom|def|fn|theorem|lemma|inductive|struct)\s+omega\b"
    r"|\bimport\s+[^;{}]*::\s*\{[^{}]*\bomega\b"
    r"|\b(?:inductive|struct)\s+\w+[^;{}]*\{[^{}]*\bomega\b")
OMEGA_BINDER = re.compile(
    r"\b(?:let|have)\s+omega\b|\bomega\s*(?:,|:(?!:))|[(<,]\s*omega\s*[>)]")


def omega_proofs(source, code):
    if "omega" not in code or OMEGA_DECL.search(code):
        return  # A file-level declaration may shadow the tactic.
    stack = []
    context = None
    proof = False
    previous = None
    declaration = 0
    for token in PROOF_TOKEN.finditer(code):
        t = token[0]
        if previous in (".", "::") and t.isidentifier():
            previous = None
            continue
        if t in ("theorem", "lemma", "fn", "axiom", "const", "def"):
            declaration = token.start()
            context = "header" if t in ("theorem", "lemma") else None
        elif t == "have" and CONTEXT["have"].match(code, token.end()):
            context = "header"
        elif t == ":" and context == "header":
            context = "goal"
        elif t == ":=" and context in ("header", "goal"):
            context = "rhs"
        elif t in CLOSE:
            body = t == "{" and (context == "goal" or previous == "by" or
                                 (context == "rhs" and previous == ":="))
            stack.append((CLOSE[t], None if body else context, proof))
            context, proof = None, body
        elif t in CLOSE.values():
            if not stack:
                return
            close, context, proof = stack.pop()
            if t != close:
                return
        elif t == ";":
            context = None
        elif t == "omega":
            block = proof and previous in ("{", ";")
            term = (context == "goal" and previous == "=" or
                    context == "rhs" and previous == ":=")
            if (block or term) and not OMEGA_BINDER.search(code, declaration, token.start()):
                if block and (call := OMEGA_LOCALS.match(source, token.start())):
                    yield token.start(), call.end()
                elif re.match(r"\s*}" if block else r"\s*;", code[token.end():]):
                    yield token.start(), token.end()
        previous = t


# K1 omega reads local hypotheses from context. Only erase an explicit
# selection of local names, never proof expressions or comments.
OMEGA_LOCALS = re.compile(r"omega\(\s*[^\W\d]\w*(?:\s*,\s*[^\W\d]\w*)*\s*\)(?=\s*})")


REWRITE_PUNCT = re.compile(r"[(){}\[\]⟨⟩,;]")
REWRITE_OPEN = re.compile(r"\s*\(")
REWRITE_LABEL = re.compile(r"\s*(in)\s*(:=)")


def rewrite_edits(source, code, start, end, is_bound):
    """Lower a call or a statement whose continuation is the block suffix."""
    opening = REWRITE_OPEN.match(code, end)
    if not opening and not re.match(r"\s+[^\W\d]", code[end:end+80]):
        return
    first = opening.end() if opening else end
    stack = []
    commas = []
    semi = None
    for token in REWRITE_PUNCT.finditer(code, first):
        ch = token[0]
        if ch in CLOSE:
            stack.append(CLOSE[ch])
        elif ch in ",;":
            if not stack and semi is None:
                if ch == ",":
                    commas.append(token.start())
                elif opening:
                    return
                else:
                    semi = token.start()
        elif stack:
            if stack.pop() != ch:
                return
        else:
            close = token.start()
            break
    else:
        return

    edits = []
    label = None
    if opening:
        if ch != ")" or not commas:
            return
        last = commas.pop()
        # Legacy occurrences start at one. K1 attaches a zero-based
        # occurrence to the rule. Do not guess for multiple rules or lists.
        if re.match(r"\s*at\s*:=", code[last+1:close]):
            at = re.fullmatch(r"\s*at\s*:=\s*([1-9][0-9]{0,8})\s*", source[last+1:close])
            if len(commas) != 1 or not at:
                return
            edits.extend([(first, first, "("), (commas[0], commas[0], f", {int(at[1])-1})"),
                          (last, close, "")])
            close = last
            last = commas.pop()
        # Tactics take positional arguments only. Keep any intervening trivia.
        label = REWRITE_LABEL.match(code, last+1)
        if source[last+1:close].strip() == "refl" and not is_bound(last+1):
            edits.extend([(start, end, "by rw"), (last, close, "")])
        else:
            edits.append((start, start, "by "))
            if label:
                name_end = label.end(1)
                if not source[name_end:label.start(2)].strip():
                    name_end = label.start(2)
                edits.append((label.start(1), name_end, ""))
                stop = label.end(2)
                while source[stop:stop+1] in (" ", "\t"):
                    stop += 1
                edits.append((label.start(2), stop, ""))
    else:
        if ch != "}" or semi is None:
            return
        last = semi
        tail = source[semi+1:close]
        end += int(source[end] == " ")
        if not code[semi+1:close].strip() or (tail.strip() == "refl" and not is_bound(semi+1)):
            # Legacy proofs can end immediately after the semicolon.
            stop = semi + 1 + (len(tail.rstrip()) if tail.strip() == "refl" else 0)
            edits.extend([(start, end, "by rw("), (semi, stop, ")")])
        else:
            edits.extend([(start, end, "by rewrite("), (semi, semi+1, ", {"),
                          (close, close, "}) ")])

    # Legacy "in" transports a hypothesis forward. A goal-directed tactic
    # must undo the same steps in reverse order to reach the hypothesis.
    if label and commas:
        rules = []
        left = first
        for right in commas + [last]:
            text = source[left:right].strip()
            if re.fullmatch(r"\w+(?:\.\w+)*", text):
                rules.append("-" + text)
            elif match := re.fullmatch(r"sym\((\w+(?:\.\w+)*)\)", text):
                rules.append(match[1])
            else:
                return  # Complex arguments can contain other edits or comments.
            left = right + 1
        edits.append((first, last, ", ".join(reversed(rules))))
        return edits

    # Reverse rules only, never a sym call in the continuation or a subterm.
    for stop in commas + [last]:
        rule = re.fullmatch(r"\s*(sym)\(\s*\w+(?:\.\w+)*\s*\)\s*", code[first:stop])
        if rule:
            edits.append((first + rule.start(1), first + rule.end(1), "" if label else "-"))
        elif label:
            edits.extend([(first, first, "-("), (stop, stop, ")")])
        first = stop + 1
    return edits


def convert(source):
    code = TRIVIA.sub(mask, source)
    proofs = dict(omega_proofs(source, code))
    bound = list(refl_bindings(code))

    def is_bound(pos):
        return any(start <= pos < end for start, end in bound)

    edits = list(surface_edits(source, code, proofs, is_bound))
    constructors = set()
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
        if word == "rewrite":
            if re.search(r"\b(?:fn|theorem|def|by\s*\{)\s*$", code[max(0, i-80):i]):
                continue
            rewrite = rewrite_edits(source, code, i, end, is_bound)
            if rewrite:
                edits.extend(rewrite)
                continue
        if i in proofs:
            edits.append((i, proofs[i], "by omega"))
            continue
        if word in ("omega", "linarith"):
            if re.search(r"\b(?:import|fn|theorem|def)\s+$", code[max(0, i-80):i]):
                continue
        if word in CONTEXT and not CONTEXT[word].match(code, end):
            continue
        if word in ("let", "have"):
            sep = binding(code, end)
            if sep and sep[0] in ("=", ":=", "<-", "←"):
                # K1's have requires an annotation. An inferred proof
                # binding uses let, with the same name and scope.
                if (word == "have" and sep[0] in ("=", ":=")
                        and re.fullmatch(r"\s+\w+\s*", code[end:sep.start()])):
                    edits.append((i, end, "let"))
                if sep[0] == "=":
                    j = sep.start()
                    before = "" if source[j-1].isspace() else " "
                    after = "" if source[j+1:j+2].isspace() else " "
                    edits.append((j, j+1, before + ":=" + after))
                continue
            word = "unresolved " + word
        elif word in ("record", "inductive"):
            if word == "inductive":
                header = INDUCTIVE_HEADER.match(code, end)
                if header:
                    for pos in nested(code, header):
                        hits["nested inductive"].add(line + code.count("\n", i, pos))
                continue
            header = HEADER.match(code, end)
            body = header and record_body(code, header)
            if body and not re.search(r"\bextends\b", code[end:body]):
                close = code.find("}", body)
                if close >= 0 and simple_fields(code[body:close]):
                    edits.append((i, end, "struct"))
                    # With no value parameters, R(args) is a constructor or
                    # pattern. The type itself is written R or R<T>.
                    if header[2] == "{":
                        constructors.add(header[1])
                    continue
            word = "complex record"
        elif word == "by":
            tactic = NAME.match(code, end)
            if tactic:
                tactic_pos = tactic.start(1)
                if tactic[1] == "omega" or (tactic[1] in ("rw", "rw_then", "rewrite") and
                                             code[tactic.end():].lstrip().startswith("(")):
                    continue
                word += " " + tactic[1]
        elif word in ("<-", "←"):
            word = "monadic bind"
        hits[word].add(line)

    if constructors:
        names = "|".join(sorted(constructors))
        for call in re.finditer(r"(?<![\w.:'?])(?:" + names + r")(?=\()", code):
            edits.append((call.start(), call.start(), "Mk"))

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
    # A quote in a byte literal must not mask the next binding.
    assert convert("""let c = b'"'; let n = 1;""")[0] == """let c := b'"'; let n := 1;"""

    assert convert("let x = b'; let n = 1;")[0] == "let x := b'; let n := 1;"
    unchanged = [
        "fn f<A>({x: A}, a, b: Nat) -> A { x }",
        "have h: a = b := proof;",
        "{ if l.same(r) { x = y; } else { x = z; }; x }",
        "{ if l.same(r) { one } else { one.add(r, id) }; tail }",
        "let f := λ have b => have;",
        "{ by omega }", "{ by rw(p) }",
        "theorem same(a: Nat): a = a { Refl() }",
        'let s := "by omega // let x = 2; \\"record\\""; // while',
        "/* calc\nrecord R { x: T } */ let c := '=';",
        "import tactic for tactics; fn g(have: T, by: Nat) { have }",
    ]
    cases = [
        ("theorem t: T { /* omega */ omega }", "theorem t: T { /* omega */ by omega }"),
        ("lemma t: T { have h: P := p; omega }", "lemma t: T { have h: P := p; by omega }"),
        ("lemma t: T := omega;", "lemma t: T := by omega;"),
        ("theorem t: x = y = omega;", "theorem t: x = y { by omega }"),
        ("by { omega }", "by { by omega }"),
        ('have h: P = omega; // { omega }', 'have h: P := by omega; // { omega }'),
        ('"{ omega }" /* = omega; */', '"{ omega }" /* = omega; */'),
        ("record R<M>(s: S<M>(a, f(b))) { x: F(n := 1) }",
         "struct R<M>(s: S<M>(a, f(b))) { x: F(n := 1) }"),
        ("record R { x: T := y }", "record R { x: T := y }"),
        ("theorem same(a: Nat): a == a = refl;", "theorem same(a: Nat): a = a { Refl() }"),
        ("{ if l.same(r) { one } else { one.add(r, id) } }",
         "{ match l.same(r) { True => one , False => one.add(r, id) } }"),
        ("{ if a.same(b) { x } /* keep */ else { y } }",
         "{ match a.same(b) { True => x , /* keep */ False => y } }"),
        ("{ rewrite(p, refl) }", "{ by rw(p) }"),
        ("{ rewrite(p, f(x, y), refl) }", "{ by rw(p, f(x, y)) }"),
        ("{ rewrite(p, in := f(x, y)) }", "{ by rewrite(-(p), f(x, y)) }"),
        ("{ rewrite(h, k, at := 2) }", "{ by rewrite((h, 1), k) }"),
        ("{ rewrite(sym(h), refl, at := 1) }", "{ by rw((-(h), 0)) }"),
        ("{ rewrite(p, sym(q), in := k) }", "{ by rewrite(q, -p, k) }"),
        ("{ rewrite(sym(p), in := k) }", "{ by rewrite((p), k) }"),
        ("{ rewrite p; }", "{ by rw(p) }"),
        ("{ rewrite p; refl }", "{ by rw(p) }"),
        ("{ rewrite f({ rewrite h; k }); z }", "{ by rewrite(f({ by rewrite(h, { k }) }), { z }) }"),
        ("lemma t: T { rewrite p; omega(h) }", "lemma t: T { by rewrite(p, { by omega }) }"),
        ("{ rewrite(p, q, h) }", "{ by rewrite(p, q, h) }"),
        ("{ rewrite p; let x = f(); x }", "{ by rewrite(p, { let x := f(); x }) }"),
        ("{ rewrite p; rewrite q; h }", "{ by rewrite(p, { by rewrite(q, { h }) }) }"),
        ("{ rewrite(sym(h), sym(x.eq), sym(k)) }", "{ by rewrite(-(h), -(x.eq), sym(k)) }"),
        ("{ rewrite sym(h); proof }", "{ by rewrite(-(h), { proof }) }"),
        ("{ rewrite(p, /* keep */ in := k) }", "{ by rewrite(-(p), /* keep */ k) }"),
        ("by { omega(h1, h2) }", "by { by omega }"),
        ("fn merge(self a, b: T) → T { a }", "fn merge(a, b: T) → T { a }"),
        ("fn Box::id<A>(self x: Box<A>) → Box<A> { x }",
         "namespace Box { fn id<A>(x: Box<A>) → Box<A> { x } }"),
        ('let s = "refl == λ"; // refl', 'let s := "refl == λ"; // refl'),
        ("λ (x: List<Nat>) => x", "|x: List<Nat>| x"),
        ("let x' = a; let y' = b;", "let x' := a; let y' := b;"),
        ("theorem N::t(): match x { _ => a } = b { p }",
         "namespace N { theorem t(): match x { _ => a } = b { p } }"),
        ("theorem N::t(): a = match x { _ => b } { p }",
         "namespace N { theorem t(): a = match x { _ => b } { p } }"),
        ("λ (refl: P) => refl", "|refl: P| refl"),
        ("λ refl => f<A,B>(refl)", "λ refl => f<A,B>(refl)"),
        ("λ refl => rewrite(p, refl)", "λ refl => by rewrite(p, refl)"),
        ("f(λ refl => x<y, refl)", "f(λ refl => x<y, Refl())"),
        ("λ refl => { rewrite p; refl }", "λ refl => { by rewrite(p, { refl }) }"),
        ("f(λ refl => g<A,B>(refl), refl)", "f(λ refl => g<A,B>(refl), Refl())"),
        ("fn N::f() -> {x: T} -> T { g }", "namespace N { fn f() -> {x: T} -> T { g } }"),
        ("f(λ refl => g(a, refl), refl)", "f(λ refl => g(a, refl), Refl())"),
        ("theorem N::t(): T = pf;", "namespace N { theorem t(): T { pf } }"),
        ("λ /*refl*/ (x: T) => x", "/*refl*/ |x: T| x"),
        ("fn id<A>(x: List<A>) → List<A> { x }", "fn id<A>(x: List<A>) → List<A> { x }"),
        ("record R<A> { x: A } fn f<A>(x: A) → R<A> { R(x) }",
         "struct R<A> { x: A } fn f<A>(x: A) → R<A> { MkR(x) }"),
        ("record D(n: Nat) { x: Nat } fn f(n: Nat) → D(n) { D(n) }",
         "struct D(n: Nat) { x: Nat } fn f(n: Nat) → D(n) { D(n) }"),
        ("record Choice { A, B }", "record Choice { A, B }"),
        ("have h: Eq<x = y> = pf;", "have h: Eq<x = y> := pf;"),
        ("let x=1;", "let x := 1;"),
        ("have h: (a = b) = pf;", "have h: (a = b) := pf;"),
        ("have h = by simp;", "let h := by simp;"),
        ("have p = trans(a, b);", "let p := trans(a, b);"),
        ("have /* note */ h := f(x);", "let /* note */ h := f(x);"),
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
    for source in (
        "fn omega(h: Nat) -> Nat { h }; fn f(h: Nat) -> Nat { omega(h) }",
        "fn f(h: Nat) -> Nat { omega(h) }",
        "fn omega(h: Nat) -> Nat { h } theorem t: T { omega(h) }",
        "import foo::{omega}; theorem t: T { omega }",
        "import foo::{a, omega, b}; theorem t: T { omega(h) }",
        "inductive T { omega } theorem t: T { omega }",
        "inductive T { a, omega(h: Nat) } theorem t: T { omega(h) }",
        "struct omega { x: Nat } theorem t: T { omega(h) }",
        "theorem t(omega: T): T { omega(h) }",
        "theorem t: T { f({ omega(h) }) }",
        "fn f(omega: Nat) -> Nat { omega }",
        "axiom t: x = omega;",
        "const omega: T; theorem t: T { omega }",
        "lemma t(x, omega: T): T { omega }",
        "theorem t(omega: T): T = omega;",
        "lemma t<omega>: T { omega }",
        "fn have(x: Nat) -> Nat { omega }",
        "theorem t: T := x = omega;",
        "theorem t: P(x = omega) { h }",
        "fn f() -> T { let x := omega; x }",
        "theorem t(omega, x: Nat): x = omega { omega }",
        "theorem t: x = omega { h }",
        "theorem t: T { let omega := h; omega }",
        "theorem t: T { f({ omega }) }",
        "theorem t: T { r.omega }",
        "λ e => { /* omega */ omega }",
    ):
        assert convert(source)[0] == source, source
    tactics = "omega linarith rw simp bv_decide grind".split()
    sample = ('// by simp\n"mutual" /* while */\nwhile mut mut\nfor x in xs {}\n'
              'inductive Tree { Node(xs: List<Tree>) }\nmutual { calc {} }\n'
              'record R extends Base { x: T }\n' + "; ".join("by " + t for t in tactics))
    expected = {"while": {3}, "mut": {3}, "for": {4}, "nested inductive": {5},
                "mutual": {6}, "calc": {6}, "complex record": {7}}
    expected.update({"by " + t: {8} for t in tactics if t != "omega"})
    assert convert(sample)[1] == expected
    assert convert("theorem t: T = omega;")[:2] == ("theorem t: T { by omega }", {})
    assert convert("theorem t: T { omega(h) }")[:2] == ("theorem t: T { by omega }", {})
    assert convert("{ omega(f(h)) }")[1] == {"omega": {1}}
    assert convert("record R(s: S(a) { x: T }")[1] == {"complex record": {1}}
    assert convert("{ rewrite(p, refl) }")[1] == {}
    assert convert("{ by rw_then(p, q, h) }")[1] == {}
    assert convert("{ rewrite(p, k, at := [1, 3]) }")[1] == {"rewrite": {1}}
    assert convert("{ rewrite p }")[1] == {"rewrite": {1}}
    print("self-test passed")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--input", type=Path)
    mode.add_argument("--scan", type=Path)
    mode.add_argument("--self-test", action="store_true")
    p.add_argument("--check", action="store_true",
                   help="run heather-k1 check on converted input (diagnostics on stderr)")
    p.add_argument("--root", type=Path,
                   help="resolve bare imports against already ported modules during --check")
    p.add_argument("--k1", default="heather-k1", help="path to the K1 CLI")
    p.add_argument("--out", type=Path)
    p.add_argument("--report", action="store_true", help="summarize scan instead of listing locations")
    args = p.parse_args()
    if ((args.out or args.check) and not args.input) or (args.report and not args.scan):
        p.error("--out/--check require --input and --report requires --scan")
    if args.root and not args.check:
        p.error("--root requires --check")
    if args.self_test:
        self_test()
    elif args.input:
        output, hits, _ = convert(args.input.read_bytes().decode())
        diagnostics(args.input, hits)
        if args.check:
            with tempfile.TemporaryDirectory() as tmp:
                path = Path(tmp) / args.input.name
                path.write_bytes(output.encode())
                try:
                    root = ["--root", str(args.root)] if args.root else []
                    result = subprocess.run([args.k1, "check", *root, str(path)],
                                            capture_output=True, text=True)
                except OSError as e:
                    p.error(str(e))
                message = (result.stdout + result.stderr).replace(str(path), str(args.input))
                sys.stderr.write(message)
                if result.returncode:
                    sys.exit(result.returncode)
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
