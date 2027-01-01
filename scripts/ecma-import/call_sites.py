"""Locate the calls made by the selected ecmarkup algorithms.

Read the spelling, arguments and completion policy at each call. Cross-check
the inventory with the independent structured reader in compare-esmeta.py.
Indices into a line are zero-based Unicode offsets, end excluded.
"""
from dataclasses import dataclass
import re

from source import PARAMETER
import sv_schema
from size_steps import mathematical_return
from partial_arithmetic import mathematical_step
from bitwise_model import math_step
from rounding_model import math_step as rounding_step
from shift_model import mathematical_shift
from predicate_model import mathematical_guard
from unicode_steps import math_only

# A marker applies to the immediate call only. Preserve the original
# columns, including any effects annotations, until reporting.
PREFIX = r'(?P<marker>[?!] )?(?P<effect><emu-meta (?:suppress-)?effects="user-code">)?'
VAR = PARAMETER.pattern
DIRECT = re.compile(PREFIX + rf'(?:(?P<base>{VAR})\.)?'
                    rf'(?P<name>{VAR}|[A-Za-z][A-Za-z0-9]*(?:::[a-zA-Z]+)?|\[\[[A-Za-z]+\]\])'
                    r'(?P<early></emu-meta>)?\(')
SYNTAX = re.compile(PREFIX + r"(?P<name>[A-Z][a-zA-Z]+) of "
                    rf"(?P<base>(?:(?:the (?:first|second|derived)|this) )?\|[A-Za-z][A-Za-z0-9]*\||{VAR})"
                    rf"(?: with (?:argument (?P<arg>{VAR}(?:\.\[\[[A-Za-z]+\]\])?|\*\"[A-Za-z]+\"\*|\*null\*)|arguments (?P<first>{VAR}) and (?P<second>{VAR})))?")


@dataclass(frozen=True)
class Site:
    name: str
    kind: str
    base: str
    args: tuple[str, ...]
    marker: str
    start: int
    end: int
    captured: bool = False

    @property
    def interface(self):
        # Several independent sections define mathematical values with
        # different domains. Preserve the unqualified name for ESMeta.
        if self.name == "MV":
            node = re.fullmatch(r"(?:the (?:first|second) )?\|(\w+)\|", self.base)
            if node and node[1] in sv_schema.MV:
                return f"MV[{node[1]}]"
        return self.name

    @property
    def identity(self):
        return self.kind, self.name, self.marker, len(self.args)


def arguments(line, start):
    """Split a call at top-level commas, including calls, Lists and record literals."""
    pairs = {"(": ")", "«": "»", "{": "}"}
    pending = [")"]
    result = []
    for i in range(start, len(line)):
        ch = line[i]
        if ch == "," and len(pending) == 1:
            result.append(line[start:i].strip())
            start = i + 1
        elif ch in pairs:
            pending.append(pairs[ch])
        elif ch in pairs.values():
            if ch != pending.pop():
                break
            if not pending:
                if result or start < i:
                    result.append(line[start:i].strip())
                if not all(result):
                    raise ValueError(f"empty argument at column {start + 1}")
                return tuple(result), i + 1
    raise ValueError(f"unbalanced call at column {start}")


def local_marker(line):
    """Recognize an unwrap of a saved result without counting a call."""
    match = re.search(rf"(?P<marker>[?!]) (?P<name>{VAR})\.$", line)
    if not match:
        return None
    before = line[:match.start()].lstrip().removeprefix("1. ")
    if match["marker"] == "?" and (before == "Return " or before.endswith(", return ")):
        return match
    if match["marker"] == "!" and before == f"Set {match['name']} to ":
        return match
    return None


def calls(line):
    # Contains is an infix syntax-directed operation. The terminal
    # argument is a grammar symbol, distinct from a String literal.
    if m := re.fullmatch(rf"\s*1\. Let {VAR} be ({VAR}) Contains (`[a-z]+`)\.", line):
        return [Site("Contains", "syntax", m[1], (m[2],), "", m.start(1), m.end(2))]
    if "(" in line and (math_only(line) or mathematical_return(line) or mathematical_guard(line)
                        or mathematical_step(line) or mathematical_shift(line) or math_step(line) or rounding_step(line)):
        return []
    # TypedArray byte addresses parenthesize the product of the
    # mathematical index and the element width. No call is nested here.
    if re.fullmatch(rf"1\. Let {VAR} be \(ℝ\({VAR}\) × {VAR}\) \+ {VAR}\.", line.lstrip()):
        return []
    # The two parenthesized range bounds in GetValueFromBuffer
    # are annotations, not calls. Check the complete shape, including
    # the repeated lower bound, before skipping them.
    if re.fullmatch(
            rf"1\. Let {VAR} be a List whose elements are bytes from {VAR} at indices in the interval from "
            rf"({VAR}) \(inclusive\) to \1 \+ {VAR} \(exclusive\)\.", line.lstrip()):
        return []
    found = []
    openings = set()
    markers = set()
    for pattern in (DIRECT, SYNTAX):
        for match in pattern.finditer(line):
            name = match["name"]
            base = match["base"] or ""
            marker = (match["marker"] or "").strip()
            if marker:
                markers.add(match.start("marker"))
            start = match.start("base" if base and pattern == DIRECT else "name")
            if pattern == SYNTAX:
                # A context component on the left of a Set is a field.
                # Still scan the right side for calls and their markers.
                if (not marker and name in ("Function", "Realm", "ScriptOrModule")
                        and line[:match.start()].lstrip().removeprefix("1. ") == "Set the "
                        and match[0] == f"{name} of {base}" and base.startswith("_")
                        and line[match.end():].startswith(" to ")):
                    continue
                # The Directive Prologue is an initial subsequence, not an SDO.
                if (name == "Prologue" and base in ("|ScriptBody|", "|FunctionBody|")
                        and line[:match.start()].endswith("the Directive ")
                        and line[match.end():].startswith(" contains a Use Strict Directive,")):
                    continue
                # This selects a record by agent signifier. The actual
                # call is AgentSignifier() later on the same line.
                if (name == "Record" and line[:match.start("name")].endswith("the Agent Events ")
                        and line[match.end():].startswith(".[[EventsRecords]] whose [[AgentSignifier]] is ")):
                    continue
                args = tuple(v for v in (match["arg"], match["first"], match["second"]) if v)
                suffix = line[match.end():]
                if suffix.startswith(" with argument") or (args and re.match(rf",? (?:and|or) {VAR}", suffix)):
                    raise ValueError("unsupported syntax-directed argument list")
                end = match.end()
                kind = "syntax"
            else:
                openings.add(match.end() - 1)
                args, end = arguments(line, match.end())
                # In ES2025 the effect annotation on a method can end
                # just before the argument list. Keep the original span
                # so source columns and the ? marker stay attached.
                if match["early"] and (not base or match["effect"] != '<emu-meta effects="user-code">'
                                       or line.startswith("</emu-meta>", end)):
                    raise ValueError("unexpected closing method annotation")
                # The upper bound on the string loop is a mathematical
                # minimum. Its arguments are checked by the loop reader.
                if name == "min" and not base and not marker and re.fullmatch(
                        rf"For each integer {VAR} such that 0 ≤ {VAR} &lt; min\({VAR}, {VAR}\), in ascending order, do",
                        line.lstrip().removeprefix("1. ")):
                    continue
                if name.startswith("[[") and not base:
                    raise ValueError(f"no receiver for {name}")
                if name.startswith("_"):
                    if base:
                        raise ValueError("local conversion operation cannot have a receiver")
                    kind = "closure"
                else:
                    kind = "method" if base else "numeric" if "::" in name else "operation"
            # Completion saves the result without propagating a throw.
            # Only the direct child is captured. Preserve its actual
            # source marker for comparison with the structured tree.
            captured = any(s.name == "Completion" and s.kind == "operation"
                           and line[s.start:s.end] == "Completion(" + line[start:end] + ")"
                           and s.start + len("Completion(") == start for s in found)
            found.append(Site(name, kind, base, args, marker, start, end, captured))
    for match in re.finditer(r"\(|[?!] ", line):
        i = match.start()
        if match[0] == "(":
            # Parentheses declare the argument of a captured setter.
            if line[:i].endswith(" be a new Abstract Closure with parameters ") and re.match(
                    rf"\({VAR}\) that captures {VAR} and {VAR} and performs the following steps when called:$", line[i:]):
                continue
            # A code unit may carry its Unicode name in parentheses.
            if line[:i].endswith("the code unit 0x0020 ") and line[i:].startswith("(SPACE),"):
                continue
            if line[:i].endswith("the string-concatenation of 0x0023 ") and line[i:].startswith("(NUMBER SIGN) and "):
                continue
            if i in openings or line[i:].startswith('(see <emu-xref ') or line[:i].endswith(("ℝ", "ℤ", "𝔽")):
                continue
        elif i in markers:
            continue
        # The operation reader checks the binding and the throw test.
        elif (local := local_marker(line)) and local.start() == i:
            continue
        raise ValueError(f"unrecognized call or marker at column {i + 1} in {line!r}")
    return sorted(found, key=lambda call: call.start)


def compare_calls(rule, structured):
    # Compare in source order, including each nested call after its parent.
    expected = [site.identity for line in rule.steps for site in calls(line)]
    for i, (left, right) in enumerate(zip(expected, structured), 1):
        if left != right:
            raise ValueError(f"{rule.label}: call {i}: ecmarkup {left}, ESMeta {right}")
    if len(expected) != len(structured):
        raise ValueError(f"{rule.label}: {len(expected)} ecmarkup calls but {len(structured)} in ESMeta")


def coverage(algorithms, targets, audited):
    """Count each source call once, before adding prose or table witnesses.

    A single block can define several concrete targets. Keep the original
    invocation sequences even when a later pass inserts recovered calls.
    compare_calls still checks the complete order after those insertions.
    """
    expected = {a.key: a for a in algorithms}
    if len(expected) != len(algorithms) or expected.keys() != targets.keys():
        raise ValueError("missing, duplicate or extra source body in call coverage")
    total = structured = repeated = 0
    gaps = []
    for key, rule in expected.items():
        cases = targets[key]
        if not cases or any(case != cases[0] for case in cases[1:]):
            raise ValueError(f"{rule.name}: inconsistent structured calls across grammar targets")
        raw = cases[0]
        structured += len(raw)
        repeated += len(raw) * (len(cases) - 1)
        seen = 0
        absent = []
        for line in rule.steps:
            for site in calls(line):
                total += 1
                if seen < len(raw) and site.identity == raw[seen]:
                    seen += 1
                else:
                    absent.append(site.marker + site.interface)
        if seen != len(raw):
            raise ValueError(f"{rule.name}: unexpected or reordered structured call")
        if absent:
            gaps.append(f"{rule.name} ({', '.join(absent)})")
    if structured + repeated != audited:
        raise ValueError("structured call count differs from the invocation audit")
    result = (f"{structured}/{total} source calls have structured invocations. "
              f"Expanding grammar alternatives adds {repeated} comparisons.")
    if gaps:
        result += "\nCalls accounted for outside the invocation tree — " + ", ".join(gaps)
    return result
