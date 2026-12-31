"""Select the parameter uniqueness and local use-strict early errors.

Read whole lists with their production, including grammar references
inside list items. Keep locations for the surrounding conditions too.
The index distinguishes the selection from a full early error check.
"""
from collections import Counter
from dataclasses import dataclass
import re

import parameter_grammar as p
import strict_schema as s


def section(name):
    return "sec-" + name + "-static-semantics-early-errors"


LISTS = section("parameter-lists")
FUNCTIONS = section("function-definitions")
METHODS = section("method-definitions")
ARROWS = section("arrow-function-definitions")
ASYNC_ARROWS = section("async-arrow-function-definitions")
FLAVORS = {
    FUNCTIONS: ("Ordinary", "Function", ""),
    section("generator-function-definitions"): ("Generator", "Generator", ""),
    section("async-generator-function-definitions"): ("AsyncGenerator", "AsyncGenerator", "`async` "),
    section("async-function-definitions"): ("Asynchronous", "AsyncFunction", "`async` "),
}
PROSE = dict.fromkeys([LISTS, *FLAVORS, METHODS, ARROWS, ASYNC_ARROWS])


@dataclass(frozen=True)
class Site:
    pattern: str
    parameter: str
    body: str
    unique: str = ""


def heads():
    """Pair the grammar of each early error list with its Heather pattern."""
    result = {
        (LISTS, "UniqueFormalParameters : FormalParameters"): Site("Unique", p.FORMALS, ""),
        (LISTS, "FormalParameters : FormalParameterList"): Site("Regular", p.LIST, ""),
        (FUNCTIONS, "FunctionBody : FunctionStatementList"): Site("FunctionBody", "", "FunctionStatementList"),
        (ARROWS, "ArrowFunction : ArrowParameters `=>` ConciseBody"):
            Site("Arrow(ps, xs)", p.ARROW, "ConciseBody", "cover"),
        (ARROWS, "ArrowParameters : CoverParenthesizedExpressionAndArrowParameterList"):
            Site("ArrowParameters", p.ARROW, ""),
        (METHODS, "MethodDefinition : `set` ClassElementName `(` PropertySetParameterList `)` `{` FunctionBody `}`"):
            Site("Setter(ps, xs)", p.SETTER, "FunctionBody", "setter"),
        (ASYNC_ARROWS, "AsyncArrowFunction : `async` AsyncArrowBindingIdentifier `=>` AsyncConciseBody"):
            Site("AsyncBare(xs)", p.ASYNC, "AsyncConciseBody", "one"),
        (ASYNC_ARROWS, "AsyncArrowFunction : CoverCallExpressionAndAsyncArrowHead `=>` AsyncConciseBody"):
            Site("AsyncCover(ps, xs)", p.COVER, "AsyncConciseBody", "unique"),
    }
    for clause, (kind, node, prefix) in FLAVORS.items():
        star = "`*` " if "Generator" in node else ""
        fn = prefix + "`function` " + star
        body = node + "Body"
        tail = f"`(` FormalParameters `)` `{{` {body} `}}`"
        grammar = (f"{node}Declaration : {fn}BindingIdentifier {tail} {fn}{tail} "
                   f"{node}Expression : {fn}BindingIdentifier? {tail}")
        result[clause, grammar] = Site(f"Function({kind}, ps, xs)", p.FORMALS, body, "strict")
        method = {"Function": "MethodDefinition", "AsyncFunction": "AsyncMethod"}.get(node, node + "Method")
        grammar = f"{method} : {prefix}{star}ClassElementName {tail.replace(p.FORMALS, p.UNIQUE)}"
        result[METHODS if clause == FUNCTIONS else clause, grammar] = Site(f"Method({kind}, ps, xs)", p.UNIQUE,
                                                                          body, "unique")
    return result


HEADS = heads()
UNIQUE = "UniqueFormalParameters : FormalParameters"
REGULAR = "FormalParameters : FormalParameterList"
ERROR = "It is a Syntax Error if "
DUPLICATE = "the BoundNames of |{}| contains any duplicate elements."


@dataclass(frozen=True)
class Rule:
    test: str
    first: bool = True
    second: bool = False
    join: str = "&&"


def signed(text, prefix, suffix):
    match = re.fullmatch(re.escape(prefix) + r"\*(true|false)\*" + re.escape(suffix), text)
    if not match:
        raise ValueError(f"unexpected early error condition {text!r}")
    return match[1] == "true"


def condition(site, text):
    op = {"ConciseBody": s.ARROW, "AsyncConciseBody": s.ASYNC}.get(site.body, s.BODY)
    if "ContainsUseStrict" in text:
        first = f"{ERROR}{op} of |{site.body}| is "
        second = f" IsSimpleParameterList of |{site.parameter}| is "
        match = re.fullmatch(re.escape(first) + r"\*(true|false)\* (and|or)" + re.escape(second)
                             + r"\*(true|false)\*\.", text)
        if not match:
            raise ValueError(f"unexpected directive error {text!r}")
        return Rule("directive", match[1] == "true", match[3] == "true", "&&" if match[2] == "and" else "||")
    if "the Early Error rules for" in text:
        return Rule("strict", signed(text, "If IsStrict(|FormalParameters|) is ",
                                     f", the Early Error rules for <emu-grammar>{UNIQUE}</emu-grammar> are applied."))
    if text == ERROR + DUPLICATE.format(site.parameter):
        return Rule("duplicates")
    if "IsSimpleParameterList" in text:
        return Rule("complex", signed(text, f"{ERROR}IsSimpleParameterList of |{site.parameter}| is ",
                                      " and " + DUPLICATE.format(site.parameter)))
    return None


def expected(site):
    if not site.unique:
        return {"Unique": ["duplicates"], "Regular": ["complex"]}.get(site.pattern, [])
    if site.unique == "one":
        return []
    extra = {"strict": ["strict"], "setter": ["duplicates"]}.get(site.unique, [])
    return ["directive", *extra]


GROUP = re.compile(r"<emu-grammar>(.*?)</emu-grammar>\s*<ul>(.*?)</ul>", re.S)
ITEM = re.compile(r"<li>(.*?)</li>", re.S)


def source(text):
    """The same production can occur inside another rule as a cross-reference."""
    from source import clauses

    found = {}
    spans = {}
    for name, block in clauses(text, PROSE).items():
        offset = text.count("\n", 0, text.index(block))

        def line(pos):
            return 1 + offset + block.count("\n", 0, pos)

        body = re.sub(r"<emu-note>\s*<p>[^<]+</p>\s*</emu-note>", lambda m: " " * len(m[0]), block)
        header = "<h1>Static Semantics: Early Errors</h1>"
        content = body.split(">", 1)[1].strip().removesuffix("</emu-clause>")
        if not content.startswith(header) or GROUP.sub("", content[len(header):]).strip():
            raise ValueError(f"unexpected early error markup in {name}")
        for match in GROUP.finditer(body):
            grammar = " ".join(match[1].split())
            site = HEADS.get((name, grammar))
            if not site or site in found or ITEM.sub("", match[2]).strip():
                raise ValueError(f"unknown or duplicate early error list {grammar}")
            rules = []
            rows = []
            for item in ITEM.finditer(match[2]):
                first = match.start(2) + item.start()
                rule = condition(site, " ".join(item[1].split()))
                if rule:
                    rules.append(rule)
                rows.append([line(first), line(first + len(item[0])), rule.test if rule else None])
            if not rows or Counter(r.test for r in rules) != Counter(expected(site)):
                raise ValueError(f"missing, extra or misplaced parameter early error in {grammar}")
            found[site] = tuple(rules)
            spans[site.pattern] = {"clause": name, "production": grammar,
                                   "lines": [line(match.start(1)), line(match.end(1))], "items": rows}
    if set(found) != set(HEADS.values()):
        raise ValueError("missing parameter early error production")
    return tuple((site, found[site]) for site in HEADS.values()), spans
