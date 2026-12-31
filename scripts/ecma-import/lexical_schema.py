"""Read every early error for a let or const declaration."""
from dataclasses import dataclass
import re

import bound_grammar as g
import early_lists
import syntax_grammar

CLAUSE = "sec-let-and-const-declarations-static-semantics-early-errors"
PROSE = {CLAUSE: None}
LEXICAL = "LexicalDeclaration : " + next(g.variants("LexicalDeclaration"))[0]
BINDING = "LexicalBinding : " + next(g.variants("LexicalBinding"))[0]
USING = "UsingDeclaration : `using` BindingList `;`"
AWAIT = "AwaitUsingDeclaration : CoverAwaitExpressionAndAwaitUsingDeclarationHead BindingList `;`"
COVER = "|CoverAwaitExpressionAndAwaitUsingDeclarationHead| must cover an |AwaitUsingDeclarationHead|."
ERROR = "It is a Syntax Error if "
NAMES = ERROR + r"the BoundNames of \|BindingList\| (contains|does not contain) "
MISSING = (ERROR + r"\|Initializer\| is (not )?present (and|or) IsConstantDeclaration of the "
           r"\|LexicalDeclaration\| containing this \|LexicalBinding\| is \*(true|false)\*\.")


@dataclass(frozen=True)
class Rules:
    word: str
    contains: bool
    duplicates: bool
    absent: bool
    conjunction: bool
    constant: bool


def source(text, *, extended=False):
    if not extended:
        shapes = {name: g.SHAPES[name] for name in ("LexicalDeclaration", "LexicalBinding", "BindingList")}
        syntax_grammar.source(text, shapes, g.definition)
    groups = early_lists.read(text, CLAUSE)
    expected = [LEXICAL, USING, AWAIT, BINDING] if extended else [LEXICAL, BINDING]
    if [group.production.text for group in groups] != expected:
        raise ValueError("missing or changed lexical early error production")
    declaration, *extra, binding = groups
    if len(declaration.items) != 2 or len(binding.items) != 1:
        raise ValueError("missing or extra lexical early error")
    if extended:
        using, awaited = extra
        shared = [i.text for i in declaration.items]
        if ([i.text for i in using.items] != shared or [i.text for i in awaited.items] != [COVER, *shared]):
            raise ValueError("different using declaration early errors or cover requirement")
    forbidden, duplicate = declaration.items
    initializer, = binding.items
    word = re.fullmatch(NAMES + r'\*"([a-z]+)"\*\.', forbidden.text)
    unique = re.fullmatch(NAMES + r"any duplicate entries\.", duplicate.text)
    missing = re.fullmatch(MISSING, initializer.text)
    if not word or not unique or not missing:
        raise ValueError("unsupported lexical early error")
    rules = Rules(word[2], word[1] == "contains", unique[1] == "contains",
                  bool(missing[1]), missing[2] == "and", missing[3] == "true")
    lines = {}
    for tag, group, item in (("forbidden", declaration, forbidden), ("duplicate", declaration, duplicate),
                             ("initializer", binding, initializer)):
        lines[tag] = {"production": [group.production.first, group.production.last], "test": [item.first, item.last]}
    return rules, lines


def reference(text, lines):
    """Locate the SDO, retaining the enclosing-node qualification in the index."""
    from call_sites import Site

    lo, hi = lines
    condition = " ".join(" ".join(text.splitlines()[lo-1:hi]).split())
    pattern = r"([A-Z][A-Za-z]+) of (?:the )?(\|[A-Za-z]+\|)(?: containing this \|[A-Za-z]+\|)?"
    match, = re.finditer(pattern, condition)
    return match[0], Site(match[1], "syntax", match[2], (), "", match.start(), match.end())
