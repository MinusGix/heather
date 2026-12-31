"""Read the name-conflict tests with their enclosing productions.

Record every list position, including the errors outside this selection.
The two block-level exceptions and the catch exception moved from the
web annex to the main text between ES2025 and ES2026.
"""
from dataclasses import dataclass
import re

import early_lists
import early_schema
from early_schema import section
import scope_grammar as scope

BLOCK = section("block")
SWITCH = section("switch-statement")
TRY = section("try-statement")
LOOP = section("for-statement")
EACH = section("for-in-and-for-of-statements")
SCRIPT = section("scripts")
STATIC = section("class-definitions")
MODULE = section("module-semantics")
PROSE = dict.fromkeys((BLOCK, SWITCH, TRY, LOOP, EACH, SCRIPT, STATIC, MODULE))

DUPLICATE = "duplicate"
VARIABLE = "variable"
LEXICAL = "lexical"
FORBIDDEN = "forbidden"
PAIR = DUPLICATE, VARIABLE
BOUND = "BoundNames"
ERROR = "It is a Syntax Error if "


@dataclass(frozen=True)
class Site:
    name: str
    body: str
    parameter: str = ""
    tests: tuple[str, ...] = PAIR


def sites():
    # These productions take the same alternatives as the defining
    # grammar. For grouped loop heads, preserve the order of alternatives.
    def production(node, *indices):
        cases = list(dict.fromkeys(case for case, _ in scope.cases(node)))
        return node + " : " + " ".join(cases[i] for i in indices)

    yield BLOCK, production("Block", 1), Site("block", "StatementList")
    yield SWITCH, production("SwitchStatement", 0), Site("cases", "CaseBlock")
    yield TRY, production("Catch", 0), Site("handler", "Block", "CatchParameter", (DUPLICATE, LEXICAL, VARIABLE))
    yield LOOP, production("ForStatement", 2), Site("loop", "Statement", "LexicalDeclaration", (VARIABLE,))
    yield EACH, production("ForInOfStatement", 2, 5, 8), Site("each", "Statement", "ForDeclaration",
                                                             (FORBIDDEN, VARIABLE, DUPLICATE))
    yield SCRIPT, production("Script", 1), Site("script", "ScriptBody")
    yield STATIC, production("ClassStaticBlockBody", 0), Site("static_body", "ClassStaticBlockStatementList")
    yield MODULE, production("ModuleBody", 0), Site("module_body", "ModuleItemList")
    for (clause, grammar), site in early_schema.HEADS.items():
        if not site.body:
            continue
        if not site.parameter:
            yield clause, grammar, Site("function_body", site.body)
            continue
        prefix, _, args = site.pattern.partition("(")
        if prefix in ("Function", "Method"):
            prefix += "_" + args.split(",")[0]
        name = re.sub(r"(?<=[a-z])(?=[A-Z])", "_", prefix).lower()
        yield clause, grammar, Site(name, site.body, site.parameter, (LEXICAL,))


SITES = {(clause, grammar): site for clause, grammar, site in sites()}


@dataclass(frozen=True)
class Reference:
    name: str
    node: str

    def phrase(self):
        return f"the {self.name} of |{self.node}|"


@dataclass(frozen=True)
class Test:
    name: str
    left: Reference
    right: Reference | None = None
    positive: bool = True
    word: str = ""
    exception: str = ""


@dataclass(frozen=True)
class Checks:
    site: Site
    tests: tuple[Test, ...]


WEB = "sec-block-level-function-declarations-web-legacy-compatibility-semantics"
CATCH = "sec-variablestatements-in-catch-blocks"
SIMPLE = "|CatchParameter| is <emu-grammar>CatchParameter : BindingIdentifier</emu-grammar>"


def supported(key):
    return ('the host is a web browser or otherwise supports '
            f'<emu-xref href="#{key}" title></emu-xref>')


def optional(text, site, name, earlier):
    # The optional catch clause depends on the parameter grammar even
    # in strict code. The block and switch use IsStrict independently.
    if site.name == "handler" and name == VARIABLE:
        if not earlier:
            suffix = f"<span normative-optional>, unless {SIMPLE} and {supported(CATCH)}</span>."
            if not text.endswith(suffix):
                raise ValueError("unexpected catch exception")
            text = text.removesuffix(suffix) + "."
        return text, "identifier"
    if site.name in ("block", "cases") and name == DUPLICATE:
        if earlier:
            return text, "sloppy"
        prefix = (f"<span normative-optional>, unless {supported(WEB)}, and both of the following conditions "
                  "are true:</span></p> <ul normative-optional> <li>IsStrict(this production) is ")
        suffix = ".</li> <li>The duplicate entries are only bound by FunctionDeclarations.</li> </ul>"
        match = re.fullmatch(r"<p>([^<]+)" + re.escape(prefix) + r"\*(true|false)\*" + re.escape(suffix), text)
        if not match:
            raise ValueError("unexpected duplicate function exception")
        return match[1] + ".", "strict" if match[2] == "true" else "sloppy"
    return text, ""


def read(site, name, item, earlier):
    left = Reference(BOUND, site.parameter) if site.parameter else Reference(scope.LN, site.body)
    text, exception = optional(item.text, site, name, earlier)
    if name in (LEXICAL, VARIABLE):
        right = Reference(scope.LN if name == LEXICAL else scope.VN, site.body)
        if text == ERROR + f"any element of {left.phrase()} also occurs in {right.phrase()}.":
            return Test(name, left, right, exception=exception)
    else:
        start = ERROR + left.phrase() + " "
        if name == FORBIDDEN:
            m = re.fullmatch(re.escape(start) + r'(contains|does not contain) \*"([a-z]+)"\*\.', text)
            if m:
                return Test(name, left, positive=m[1] == "contains", word=m[2])
        else:
            unit = "elements" if site.name == "handler" else "entries"
            m = re.fullmatch(re.escape(start) + rf"(contains|does not contain) any duplicate {unit}\.", text)
            if m:
                return Test(name, left, positive=m[1] == "contains", exception=exception)
    raise ValueError(f"unsupported {site.name} {name} test: {item.text}")


def selected(text):
    # ExportedBindings has a different domain. Parameter uniqueness is
    # read by early_schema. Keep both in the surrounding list index.
    return (text.startswith((ERROR + "the LexicallyDeclaredNames", "<p>" + ERROR + "the LexicallyDeclaredNames",
                             ERROR + "the BoundNames of |CatchParameter|", ERROR + "the BoundNames of |ForDeclaration|",
                             ERROR + "any element of the BoundNames", ERROR + "any element of the LexicallyDeclaredNames")))


def annex(source, clause, group):
    """Verify the older main rule and its linked web alternative together."""
    key = {BLOCK: "sec-block-duplicates-allowed-static-semantics",
           SWITCH: "sec-switch-duplicates-allowed-static-semantics", TRY: CATCH}[clause]
    start = f'<emu-annex id="{key}">'
    if source.count(start) != 1:
        raise ValueError(f"expected one earlier #{key}")
    section = source.split(start)[1].split("</emu-annex>", 1)[0]
    link = f'<emu-xref href="#{clause}"></emu-xref>'
    if clause == TRY:
        intro = f"The content of subclause {link} is replaced with the following:"
    else:
        intro = (f"The rules for the following production in {link} are modified with "
                 "the addition of the <ins>highlighted</ins> text:")
    replacement = [i.text for i in group.items]
    if clause == TRY:
        replacement[2] = replacement[2][:-1] + " unless " + SIMPLE + "."
    else:
        replacement[0] = (replacement[0][:-1] + "<ins>, unless IsStrict(this production) is *false* "
                          "and the duplicate entries are only bound by FunctionDeclarations</ins>.")
    items = "".join(f"<li>{s}</li>" for s in replacement)
    expected = f"<p>{intro}</p><emu-grammar>{group.production.text}</emu-grammar><ul>{items}</ul>"
    body, sep, rest = section.partition("</ul>")
    actual = (body + sep).partition("</h1>")[2]
    clean = re.sub(r">\s+<", "><", " ".join(actual.split()))
    clean = clean.replace("<li> ", "<li>").replace(" </li>", "</li>")
    # Only the catch annex continues with replacements in the dynamic
    # EvalDeclarationInstantiation algorithm, outside these static tests.
    if clause == TRY:
        rest, boundary, _ = rest.partition("<p>This modified behaviour also applies to `var`")
        if not boundary or not re.fullmatch(r"(?s:<emu-note>(?:(?!</?emu-note\b).)*</emu-note>)", rest.strip()):
            raise ValueError("unexpected end of catch static semantics")
    if not sep or clean != expected or rest.strip() and clause != TRY:
        raise ValueError(f"different web alternative for {clause}")
    first = 1 + source.count("\n", 0, source.index(start))
    return [first, first + (body + sep).count("\n")]


def source(text, *, earlier=False):
    from source import clauses

    found, origins = {}, {}
    wanted = dict.fromkeys(clause for clause, _ in SITES)
    for clause, body in clauses(text, wanted).items():
        for group in early_lists.groups(text, clause, body, detailed=True):
            grammar = group.production.text
            site = SITES.get((clause, grammar))
            relevant = [item for item in group.items if selected(item.text)]
            if site is None:
                if relevant:
                    raise ValueError(f"scope test on unexpected production: {grammar}")
                continue
            if site in found or len(relevant) != len(site.tests):
                raise ValueError(f"unexpected scope tests for {site.name}")
            tests = tuple(read(site, name, item, earlier)
                          for name, item in zip(site.tests, relevant, strict=True))
            found[site] = Checks(site, tests)
            labels = dict(zip(relevant, site.tests, strict=True))
            lines = {"clause": clause, "production": grammar,
                     "lines": [group.production.first, group.production.last],
                     "items": [[i.first, i.last, labels.get(i)] for i in group.items]}
            if earlier and clause in (BLOCK, SWITCH, TRY):
                lines["annex"] = annex(text, clause, group)
            origins[site.name] = lines
    missing = set(SITES.values()) - found.keys()
    if missing:
        raise ValueError("missing scope tests for " + ", ".join(sorted(site.name for site in missing)))
    return tuple(found[site] for site in SITES.values()), origins
