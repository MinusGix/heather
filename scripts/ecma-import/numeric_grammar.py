#!/usr/bin/env python3
"""Extract the two ECMAScript numeric string grammars with separators disabled."""
import argparse
import hashlib
from html import unescape
import json
from pathlib import Path
import re
import sys

import numeric_semantics
from source import DIRECTORY, REVISION, SPEC_SHA256, table
from translate import verify

UCD = "243a758f24ad7d9a900235c580d3ac97de8668e8"
UCD_SHA256 = "d62e5bab70ca74f099343f71224fa051cb1fdd61a1ab45c0488c44cfc0b6102e"
GRAMMAR = DIRECTORY / "numeric-grammar.json"
PIN = "519f2ef6a70e02f127ab31d35684d94a5b6424d0bbcd4c87827f7d9023127a23"
OUTPUT = DIRECTORY / "numeric_grammar.hthr"

CLAUSES = ("white-space", "line-terminators", "literals-numeric-literals",
           "tonumber-applied-to-the-string-type", "stringintegerliteral-grammar")
ROOTS = ("StringIntegerLiteral", "StringNumericLiteral")
KINDS = ("Binary", "Octal", "Decimal", "Hex")
HEADER = re.compile(r"^([A-Za-z]+)(?:\[Sep\])? :{2,3}(?: one of)?$")


def definition(text, clause):
    """Read only the definition at the beginning of the clause, before its children."""
    matches = list(re.finditer(rf'<emu-clause (?:oldids="[^"]+" )?id="sec-{clause}"[^>]*>', text))
    if len(matches) != 1:
        raise ValueError(f"expected one sec-{clause}")
    start = matches[0].end()
    body = re.split(r"</?emu-clause\b", text[start:], 1)[0]
    grammars = list(re.finditer(r'<emu-grammar type="definition">(.+?)</emu-grammar>', body, re.S))
    if len(grammars) != 1:
        raise ValueError(f"sec-{clause}: expected one grammar")
    block = grammars[0]
    return unescape(block[1]), 1 + text.count("\n", 0, start + block.start(1))


def productions(text, first=1):
    rule = None
    for i, raw in enumerate(text.splitlines(), first):
        line = " ".join(raw.split())
        if not line or line.startswith("//"):
            continue
        if raw[0] != " " or re.fullmatch(r"[A-Za-z]+(?:\[.*?\])? :{1,3}(?: one of)?", line):
            rule = None
            if header := HEADER.fullmatch(line):
                rule = {"line": i, "header": line, "alternatives": []}
                yield header[1], rule
        elif rule is not None:
            rule["alternatives"].append(line)


def grammar(text):
    result = {}
    for clause in CLAUSES:
        for name, prod in productions(*definition(text, clause)):
            if name in result:
                raise ValueError(f"duplicate {name}")
            result[name] = prod
    return result


def enabled(rule):
    """All roots pass ~Sep. ?Sep transports that choice down to the digit lists."""
    for line in rule["alternatives"]:
        if not line.startswith("[+Sep] "):
            yield line


def reachable(all_rules):
    need = list(ROOTS)
    selected = {}
    while need:
        name = need.pop()
        if name in selected:
            continue
        if name not in all_rules:
            raise ValueError(f"missing definition of {name}")
        rule = selected[name] = all_rules[name]
        for line in enabled(rule):
            for symbol in line.split():
                if re.fullmatch(r"`[^`]+`|<[A-Z]+>", symbol):
                    continue
                ref = re.fullmatch(r"([A-Za-z]+)(?:\[([?~])Sep\])?\??", symbol)
                if not ref:
                    raise ValueError(f"{name}: unsupported grammar symbol {symbol!r}")
                if ref[2] == "?" and "[Sep]" not in rule["header"]:
                    raise ValueError(f"{name}: unbound Sep")
                parameter = "[Sep]" in all_rules.get(ref[1], {}).get("header", "")
                if bool(ref[2]) != parameter:
                    raise ValueError(f"{name}: unexpected Sep parameter on {ref[1]}")
                need.append(ref[1])
    return dict(sorted(selected.items()))


def whitespace(text):
    result = {}
    for kind in ("white-space", "line-terminator"):
        rows = table(text, f"table-{kind}-code-points")
        for row in re.findall(r"<tr>(.*?)</tr>", rows, re.S):
            if "<td>" not in row:
                continue
            values = re.findall(r"<td>\s*(.*?)\s*</td>", row, re.S)
            if len(values) != 3 or unescape(values[2]) in result:
                raise ValueError("unexpected whitespace table row")
            result[unescape(values[2])] = values[0]
    return result


def extract(source, unicode):
    if hashlib.sha256(source).hexdigest() != SPEC_SHA256 or hashlib.sha256(unicode).hexdigest() != UCD_SHA256:
        raise ValueError(f"expected ECMA-262 {REVISION} and Unicode 17.0.0 DerivedGeneralCategory.txt at {UCD}")
    text = source.decode("utf-8")
    space = [line for line in unicode.decode("utf-8").splitlines() if re.search(r"; Zs\b", line)]
    mv = {}
    for i, line in enumerate(text.splitlines(), 1):
        if re.match(r" *The MV of <emu-grammar>(?:Binary|Octal|Hex|Decimal)Digit", line):
            mv[i] = line.strip()
    data = {"ecma262": REVISION, "unicode": UCD, "notice": "© 2026 Ecma International. © 2025 Unicode®, Inc. "
            "See LICENSE-ECMA and LICENSE-UNICODE.", "Space_Separator": space,
            "whitespace": whitespace(text), "productions": reachable(grammar(text)), "MV": mv,
            "semantics": numeric_semantics.capture(text)}
    return json.dumps(data, ensure_ascii=False, indent=2) + "\n"


def pinned():
    raw = GRAMMAR.read_bytes()
    if hashlib.sha256(raw).hexdigest() != PIN:
        raise ValueError("changed numeric grammar, check it against both upstream sources")
    return raw.decode("utf-8")


def spaces(data):
    found = []
    for token, description in data["whitespace"].items():
        if token == "<USP>":
            if description != "any code point in general category “Space_Separator”":
                raise ValueError("expected the Unicode Zs general category")
            for row in data["Space_Separator"]:
                m = re.fullmatch(r"([0-9A-F]+)(?:\.\.([0-9A-F]+))?\s*; Zs # .*", row)
                if not m:
                    raise ValueError(f"invalid Space_Separator range {row!r}")
                found.extend(range(int(m[1], 16), int(m[2] or m[1], 16) + 1))
        else:
            m = re.fullmatch(r"`U\+([0-9A-F]{4})`", description)
            if not m:
                raise ValueError(f"unexpected whitespace definition {description}")
            found.append(int(m[1], 16))
    if len(found) != len(set(found)) or any(c > 0xffff or 0xd800 <= c <= 0xdfff for c in found):
        raise ValueError("expected distinct single-code-unit spaces")
    return sorted(found)


def digit_values(lines):
    """Derive the value and radix from the MV clauses, including upper-case hex."""
    values = {k + "Digit": {} for k in KINDS}
    bases = {}
    for number, line in lines.items():
        factor = re.fullmatch(r"The MV of <emu-grammar>((?:Binary|Octal|Decimal|Hex)Digit)s :: \1s "
                              r"(NumericLiteralSeparator )?\1</emu-grammar> is \(the MV of \|\1s\| × "
                              r"([0-9]+)\) plus the MV of \|\1\|\.", line)
        if factor:
            name, separator, radix = factor.groups()
            if not separator:
                if name in bases:
                    raise ValueError(f"duplicate MV of {name}s")
                bases[name] = int(radix)
            continue
        m = re.fullmatch(r"The MV of (.+) is ([0-9]+)\.", line)
        if not m:
            raise ValueError(f"unsupported MV at line {number}")
        for grammar in m[1].split(" or of "):
            digit = re.fullmatch(r"<emu-grammar>([A-Za-z]+) :: `(.)`</emu-grammar>", grammar)
            if not digit:
                raise ValueError(f"unsupported digit at line {number}")
            name, char = digit.groups()
            if name in values:
                if char in values[name]:
                    raise ValueError(f"duplicate MV of {name} {char}")
                values[name][char] = int(m[2])
    for name, digits in values.items():
        if name not in bases or set(digits.values()) != set(range(bases[name])):
            raise ValueError(f"{name}: inconsistent digit values and positional multiplier")
    return values, bases


def compile_grammar(data):
    from numeric_automaton import Graph, SPACE

    g = data["productions"]
    values, bases = digit_values(data["MV"])
    if reachable(g) != g:
        raise ValueError("unexpected unreachable productions")
    rules = {}
    for name, rule in g.items():
        header = HEADER.fullmatch(rule["header"])
        if not header or header[1] != name:
            raise ValueError(f"wrong header for {name}")
        alts = list(enabled(rule))
        if rule["header"].endswith(" one of"):
            alts = " ".join(alts).split()
        if not alts or len(set(alts)) != len(alts):
            raise ValueError(f"expected distinct alternatives in {name}")
        rules[name] = alts
    for name, digits in values.items():
        if set(rules[name]) != {f"`{c}`" for c in digits}:
            raise ValueError(f"{name}: digit value missing from grammar")
    ws, terms = set(rules["WhiteSpace"]), set(rules["LineTerminator"])
    if bases["DecimalDigit"] != 10:
        raise ValueError("expected decimal coefficients and exponents")
    if (set(rules["StrWhiteSpaceChar"]) != {"WhiteSpace", "LineTerminator"} or ws & terms
            or ws | terms != data["whitespace"].keys()):
        raise ValueError("expected the two disjoint whitespace tables")
    white = spaces(data)
    rows = Graph(rules, values, bases).compile()
    alphabet = {c for _, row in rows for c in row}
    if SPACE not in alphabet or alphabet.intersection(white):
        raise ValueError("whitespace and numeric terminals overlap")
    if any(c > 0xffff or 0xd800 <= c <= 0xdfff for c in alphabet):
        raise ValueError("expected only basic multilingual plane scalar terminals")
    return rows, white


def generate(text):
    from numeric_automaton import emit, minimize

    data = json.loads(text)
    states, white = compile_grammar(data)
    header = (f"// StringNumericLiteral and StringIntegerLiteral from tc39/ecma262@{REVISION}.\n"
              "// © 2026 Ecma International. Space_Separator from Unicode 17.0.0. See LICENSE-ECMA and LICENSE-UNICODE.\n"
              "// Regenerate with scripts/ecma-import/numeric_grammar.py --write.\n"
              "import self::values;\n\n")
    return header + emit(minimize(states), white)


def compare_candidate(text, *, full=False):
    """The caller comparisons share the released parser. Require the same
    grammar and actions, allowing a few presentation changes between editions.
    Excerpts include only the numeric-string chapters and the two MV rules
    for StringIntegerLiteral. The CLI also checks the external definitions.
    """
    data = json.loads(pinned())
    origin = data["semantics"]
    other = numeric_semantics.capture(text)
    for step in other["StringNumericValue"]:
        for i, line in enumerate(step["steps"]):
            if line == numeric_semantics.EXPONENT.replace("; else", ". Otherwise,"):
                step["steps"][i] = numeric_semantics.EXPONENT
    rmv = other["RoundMVResult"]
    rmv["description"] = rmv["description"].replace("“", '"').replace("”", '"')
    if numeric_semantics.precision(rmv) != numeric_semantics.precision(origin["RoundMVResult"]):
        raise ValueError("different decimal rounding precision")
    numeric_semantics.plans({**data, "semantics": other})
    if full:
        numeric_semantics.integer_values(other["MV"])
        rules = reachable(grammar(text))
        if whitespace(text) != data["whitespace"] or rules.keys() != data["productions"].keys():
            raise ValueError("different whitespace or numeric grammar dependencies")
        mv = [line.strip().replace(") + the MV", ") plus the MV") for line in text.splitlines()
              if re.match(r" *The MV of <emu-grammar>(?:Binary|Octal|Hex|Decimal)Digit", line)]
        if sorted(mv) != sorted(data["MV"].values()):
            raise ValueError("different numeric digit actions")
    else:
        included = [line for line in origin["MV"].values() if "<emu-grammar>StringIntegerLiteral " in line]
        if list(other["MV"].values()) != included:
            raise ValueError("different StringIntegerLiteral MV")
        excerpt = [item for clause in CLAUSES[-2:] for item in productions(*definition(text, clause))]
        rules = dict(excerpt)
        local = {k for k, prod in data["productions"].items() if ":::" in prod["header"]}
        if len(excerpt) != len(rules) or local != rules.keys():
            raise ValueError("missing or duplicate string grammar definition")
    for name, prod in rules.items():
        if any(prod[field] != data["productions"].get(name, {}).get(field) for field in ("header", "alternatives")):
            raise ValueError(f"{name}: different numeric production")


def compare_grammar(text, directory):
    import numeric_tree

    summary = (directory / "summary").read_text(encoding="utf-8")
    if not re.match(rf"^- version: {REVISION}(?:\s|$)", summary):
        raise ValueError(f"expected ESMeta logs for tc39/ecma262@{REVISION}")
    data = json.loads(text)
    found = {}
    for name, rule in productions((directory / "grammar").read_text(encoding="utf-8")):
        if name in data["productions"] and name in found:
            raise ValueError(f"duplicate ESMeta production {name}")
        found[name] = rule
    extracted = reachable(found)
    for name, rule in data["productions"].items():
        for key in ("header", "alternatives"):
            if extracted.get(name, {}).get(key) != rule[key]:
                raise ValueError(f"{name}: different {key} in ESMeta")
    numeric_tree.compare(data, directory)
    data["productions"] = extracted
    if generate(text) != generate(json.dumps(data)):
        raise ValueError("ESMeta produces a different scanner")
    print(f"{len(extracted)} ESMeta productions matched, identical generated Heather.")


def main():
    from numeric_automaton import minimize

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="ECMA-262 2026 spec.html (requires --unicode)")
    parser.add_argument("--unicode", type=Path, help="Unicode 17.0.0 DerivedGeneralCategory.txt")
    parser.add_argument("--esmeta", type=Path, help="also check ESMeta logs/extract")
    parser.add_argument("--write", action="store_true", help="regenerate the scanner and value rules")
    args = parser.parse_args()
    if bool(args.source) != bool(args.unicode):
        parser.error("supply --source and --unicode together")
    try:
        text = extract(args.source.read_bytes(), args.unicode.read_bytes()) if args.source else pinned()
        output = generate(text)
        if args.esmeta:
            compare_grammar(text, args.esmeta)
        files = {GRAMMAR: text, OUTPUT: output, numeric_semantics.VALUES: numeric_semantics.generate(json.loads(text))}
        if args.write:
            for path, body in files.items():
                path.write_text(body, encoding="utf-8")
        verify(files)
        pinned()
        rows, white = compile_grammar(json.loads(text))
        print(f"Both numeric string goals, {len(white)} whitespace code points. "
              f"Checked reduction from {len(rows)} to {len(minimize(rows))} states.")
    except (KeyError, OSError, ValueError) as error:
        sys.exit(str(error))


if __name__ == "__main__":
    main()
