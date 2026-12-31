"""ReservedWord and the syntactic early errors for the three identifier roles."""
from dataclasses import dataclass
import re

import identifier_grammar as g

CLAUSE = "sec-identifiers-static-semantics-early-errors"
ROLES = g.KEYWORDS
BIND = "BindingIdentifier"
PARAMS = "[Yield, Await]"
# The production groups refer back to alternatives checked by identifier_grammar.
GROUPS = (
    (BIND + " : Identifier",),
    *(tuple(f"{name} : `{token}`" for name in ROLES) for token in ("yield", "await")),
    *((f"{BIND}{PARAMS} : `{token}`",) for token in ("yield", "await")),
    tuple(f"{name}{PARAMS} : Identifier" for name in ROLES),
    ("Identifier : " + g.SHAPES["Identifier"][0],),
)
KEYS = (("binding",), ("strict_literal",), ("module_literal",), ("yield_binding",), ("await_binding",),
        ("yield_name", "await_name"), ("strict", "module", "reserved"))
STRICT = "IsStrict(this production) is *true*"
MODULE = "the goal symbol of the syntactic grammar is |Module|"
NAME = "the StringValue of |IdentifierName| is "
PARAM = r"this production has an? <sub>\[(Yield|Await)\]</sub> parameter"


@dataclass(frozen=True)
class Rules:
    reserved: tuple[str, ...]
    binding: tuple[str, ...]
    strict: tuple[str, ...]
    module: str
    exceptions: tuple[str, ...]
    binding_flags: tuple[str, ...]
    name_tests: tuple[tuple[str, str], ...]


def words(lines):
    header = "ReservedWord :: one of"
    found = []
    for number, line in lines:
        if not line or line.startswith("//"):
            continue
        if not found:
            if line != header:
                raise ValueError("missing ReservedWord header")
            found.append((number, None))
        else:
            for token in line.split():
                if not re.fullmatch("`[a-z]+`", token):
                    raise ValueError(f"unsupported ReservedWord {token!r}")
                found.append((number, token[1:-1]))
    result = tuple(word for _, word in found[1:])
    if not result or len(set(result)) != len(result):
        raise ValueError("empty or duplicate ReservedWord")
    return result, {"grammar": [found[0][0], found[-1][0]], "words": {w: line for line, w in found[1:]}}


def vocabulary(text):
    blocks = [m for m in re.finditer(r'<emu-grammar type="definition">(.+?)</emu-grammar>', text, re.S)
              if re.search(r"^ *ReservedWord\s*:", m[1], re.M)]
    if len(blocks) != 1:
        raise ValueError("expected one ReservedWord definition")
    block, = blocks
    first = text.count("\n", 0, block.start(1)) + 1
    result, where = words((i, line.strip()) for i, line in enumerate(block[1].splitlines(), first))
    return block[0], result, where


def validate(grammar, rules):
    matches = re.findall(r"^ReservedWord\s*:[^\n]*(?:\n[ \t]+[^\n]+)*", grammar, re.M)
    if len(matches) != 1 or words(enumerate(line.strip() for line in matches[0].splitlines()))[0] != rules.reserved:
        raise ValueError("ESMeta ReservedWord disagrees with the selected grammar")


def word_list(sentence, prefix, pair=False):
    if sentence.startswith(prefix):
        text = sentence[len(prefix):]
        parts = re.findall(r'\*"([a-z]+)"\*', text)
        literals = [f'*"{x}"*' for x in parts]
        if len(parts) >= 2 and len(set(parts)) == len(parts) and (not pair or len(parts) == 2):
            first = ", ".join(literals[:-1])
            if first + (" or " if pair else ", or ") + literals[-1] == text:
                return tuple(parts)
    raise ValueError("unsupported list of restricted identifiers")


def decode(reserved, tests):
    if tests["strict_literal"] != STRICT or tests["module_literal"] != MODULE:
        raise ValueError("changed strict or module restriction on a keyword")
    binding = word_list(tests["binding"], STRICT + " and the StringValue of |Identifier| is either ", True)
    strict = word_list(tests["strict"], STRICT.replace("production", "phrase") + " and " + NAME + "one of ")
    module = re.fullmatch(re.escape(MODULE + " and " + NAME) + r'\*"([a-z]+)"\*', tests["module"])
    exceptions = re.fullmatch(re.escape(NAME + "the StringValue of any |ReservedWord| except for ")
                              + r"`([a-z]+)` or `([a-z]+)`", tests["reserved"])
    if not module or not exceptions:
        raise ValueError("unsupported IdentifierName restriction")
    flags, checks = [], []
    for token in ("yield", "await"):
        flag = re.fullmatch(PARAM, tests[token + "_binding"])
        check = re.fullmatch(PARAM + r' and the StringValue of \|Identifier\| is \*"([a-z]+)"\*', tests[token + "_name"])
        if not flag or not check:
            raise ValueError("unsupported grammar parameter restriction")
        flags.append(flag[1])
        checks.append(check.groups())
    return Rules(reserved, binding, strict, module[1], exceptions.groups(), tuple(flags), tuple(checks))


def source(text):
    from source import clauses

    block, reserved, locations = vocabulary(text)
    _, shapes = g.source(text)
    locations["roles"] = {node: shapes[node] for node in (*ROLES, "Identifier")}
    section = clauses(text, {CLAUSE: None})[CLAUSE]
    offset = text.index(section)

    def line(p):
        return text.count("\n", 0, offset + p) + 1

    start = re.match(r'\s*<emu-clause id="' + CLAUSE + r'">\s*<h1>Static Semantics: Early Errors</h1>', section)
    if not start:
        raise ValueError("unexpected syntactic identifier early error header")
    pos, tests, locations["errors"] = start.end(), {}, {}
    for productions, keys in zip(GROUPS, KEYS, strict=True):
        group = re.compile(r"\s*<emu-grammar>\s*([^<]+)</emu-grammar>\s*<ul>").match(section, pos)
        if not group or tuple(s.strip() for s in group[1].splitlines() if s.strip()) != productions:
            raise ValueError(f"expected identifier restrictions for {productions}")
        pos = group.end()
        for key in keys:
            entry = re.compile(r"\s*<li>\s*(It is a Syntax Error if )((?:[^<]|</?sub>)+?)\.\s*</li>").match(section, pos)
            if not entry:
                raise ValueError(f"missing or malformed {key} identifier restriction")
            tests[key] = " ".join(entry[2].split())
            locations["errors"][key] = [line(group.start(1)), line(entry.start(1))]
            pos = entry.end()
        end = re.compile(r"\s*</ul>").match(section, pos)
        if not end:
            raise ValueError(f"extra identifier restriction on {productions}")
        pos = end.end()
    if not re.fullmatch(r"\s*(?:<emu-note>\s*<p>[^<]*</p>\s*</emu-note>\s*)?</emu-clause>", section[pos:]):
        raise ValueError("unexpected material after identifier restrictions")
    return [block, section], locations, decode(reserved, tests)
