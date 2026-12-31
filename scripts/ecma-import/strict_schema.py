"""Read strict mode code, directive spellings and the body grammar."""
from dataclasses import dataclass
import re

import syntax_grammar


IS_STRICT = "sec-isstrict"
PARENT = "sec-strict-mode-code"
DIRECTIVES = "sec-directive-prologues-and-the-use-strict-directive"
PROSE = {PARENT: None, DIRECTIVES: None}
IS_HEADER = "Static Semantics: IsStrict ( _node_: a Parse Node, ): a Boolean"
BODY = "FunctionBodyContainsUseStrict"
ARROW = "ConciseBodyContainsUseStrict"
ASYNC = "AsyncConciseBodyContainsUseStrict"
SCRIPT = "ScriptIsStrict"
METHOD = {"sec-static-semantics-" + op.lower(): op for op in (BODY, ARROW, ASYNC)}
METHOD["sec-scriptisstrict"] = SCRIPT
HEADERS = {clause: f"Static Semantics: {op} ( ): a Boolean" for clause, op in METHOD.items()}

SHAPES = {
    "FunctionBody": ("FunctionStatementList[?Yield, ?Await]",),
    "GeneratorBody": ("FunctionBody[+Yield, ~Await]",),
    "AsyncFunctionBody": ("FunctionBody[~Yield, +Await]",),
    "AsyncGeneratorBody": ("FunctionBody[+Yield, +Await]",),
    "ConciseBody": ("[lookahead != `{`] ExpressionBody[?In, ~Await]", "`{` FunctionBody[~Yield, ~Await] `}`"),
    "AsyncConciseBody": ("[lookahead != `{`] ExpressionBody[?In, +Await]", "`{` AsyncFunctionBody `}`"),
    "Script": ("ScriptBody?",),
}
ALTERNATIVES = {
    BODY: ("FunctionBody : FunctionStatementList",),
    ARROW: ("ConciseBody : ExpressionBody", "ConciseBody : `{` FunctionBody `}`"),
    ASYNC: ("AsyncConciseBody : ExpressionBody", "AsyncConciseBody : `{` AsyncFunctionBody `}`"),
    SCRIPT: ("Script : ScriptBody?",),
}


def definition(node):
    params = {"FunctionBody": "[Yield, Await]", "ConciseBody": "[In]", "AsyncConciseBody": "[In]"}.get(node, "")
    return f"{node}{params} :"


def validate(grammar):
    # ESMeta renders a single excluded token as a singleton set.
    source = grammar.replace("[lookahead <! {`{`}]", "[lookahead != `{`]")
    syntax_grammar.definitions(enumerate(source.splitlines(), 1), SHAPES, definition)


def targets(op, production):
    i = ALTERNATIVES[op].index(production)
    lhs = production.split()[0]
    return tuple(f"{lhs}[{i},{j}].{op}" for j in range(2 if op == SCRIPT else 1))


PRODUCTIONS = {c: {prod: targets(op, prod)[0] for prod in ALTERNATIVES[op]} for c, op in METHOD.items()}
TARGETS = {name for op, prods in ALTERNATIVES.items() for prod in prods for name in targets(op, prod)}

def routes():
    """Body targets in the defining grammar. A Script has two presence cases."""
    for op, cases in ALTERNATIVES.items():
        for i, prod in enumerate(cases):
            node = prod.split()[0]
            names = targets(op, prod)
            for j, name in enumerate(names):
                yield node, i, {"method": op, "target": name, "rule": names[0]}
    # The flag pairs on these three single-child productions are
    # checked in SHAPES. Project the same body as for FunctionBody.
    for node in ("GeneratorBody", "AsyncGeneratorBody", "AsyncFunctionBody"):
        yield node, 0, {"method": BODY, "target": f"{node}[0,0].{BODY}", "delegate": "FunctionBody"}


# Prose that supplies the operations' predicates. The grammar token is
# compared as written. Its String value after escape processing would
# lose a distinction the specification requires here.
DEFINITION = ('A <dfn id="directive-prologue" variants="Directive Prologues">Directive Prologue</dfn> is the longest '
              'sequence of |ExpressionStatement|s occurring as the initial |StatementListItem|s or |ModuleItem|s of '
              'a |FunctionBody|, a |ScriptBody|, or a |ModuleBody| and where each |ExpressionStatement| in the '
              'sequence consists entirely of a |StringLiteral| token followed by a semicolon. The semicolon may '
              'appear explicitly or may be inserted by automatic semicolon insertion '
              '(<emu-xref href="#sec-automatic-semicolon-insertion"></emu-xref>). A Directive Prologue may be an '
              'empty sequence.')
START = ('A <dfn id="use-strict-directive" variants="Use Strict Directives">Use Strict Directive</dfn> is an '
         '|ExpressionStatement| in a Directive Prologue whose |StringLiteral| is either of the exact code point '
         'sequences ')
END = '. A Use Strict Directive may not contain an |EscapeSequence| or |LineContinuation|.'
PROLOGUE = "begins with a Directive Prologue that contains a Use Strict Directive."
FORMS = ("|FunctionDeclaration|, |FunctionExpression|, |GeneratorDeclaration|, |GeneratorExpression|, "
         "|AsyncFunctionDeclaration|, |AsyncFunctionExpression|, |AsyncGeneratorDeclaration|, "
         "|AsyncGeneratorExpression|, |MethodDefinition|, |ArrowFunction|, or |AsyncArrowFunction|")


@dataclass(frozen=True)
class Rules:
    double: str
    single: str
    eval_join: str
    function_join: str


def expect(condition, message):
    if not condition:
        raise ValueError(message)


def join(line, left, right):
    m = re.fullmatch(re.escape(left) + r" (or|and) " + re.escape(right), line)
    expect(m, f"unsupported strictness rule {line!r}")
    return "||" if m[1] == "or" else "&&"


def parse(definition, spelling, cases):
    expect(definition == DEFINITION, "unexpected directive prologue definition")
    literal = re.fullmatch(re.escape(START) + r"""`("[a-z ]+")` or `('[a-z ]+')`""" + re.escape(END), spelling)
    expect(literal, "expected two literal directive tokens")
    expect(len(cases) == 6, "expected six cases of strict mode code")
    global_, module, cls, eval_, fun, dyn = cases
    expect(global_ == "Global code is strict mode code if it " + PROLOGUE, "wrong global rule")
    expect(module == "Module code is always strict mode code.", "wrong module rule")
    expect(cls == "All parts of a |ClassDeclaration| or a |ClassExpression| are strict mode code.", "wrong class rule")
    direct = join(eval_, "Eval code is strict mode code if it " + PROLOGUE[:-1],
                  "if the call to `eval` is a direct eval that is contained in strict mode code.")
    inherit = join(fun, f"Function code is strict mode code if the associated {FORMS} is contained in strict mode code",
                   "if the code that produces the value of the function's [[ECMAScriptCode]] internal slot " + PROLOGUE)
    expect(dyn == ("Function code that is supplied as the arguments to the built-in Function, Generator, "
                   "AsyncFunction, and AsyncGenerator constructors is strict mode code if the last argument is a "
                   "String that when processed is a |FunctionBody| that " + PROLOGUE), "wrong dynamic function rule")
    return Rules(literal[1], literal[2], direct, inherit)


def source(text):
    blocks, origins = syntax_grammar.source(text, SHAPES, definition)
    # The parameter grammar already includes both complete arrow blocks.
    parts = [block for block in blocks if not re.search(r"^ *(?:Async)?ConciseBody\[In\] :", block, re.M)]

    # Verify the enclosing clauses too. In particular a list copied into
    # an example or another clause cannot stand in for the normative one.
    from source import clauses
    sections = clauses(text, PROSE)

    def select(clause, name, pattern):
        block = sections[clause]
        found = list(re.finditer(pattern, block, re.S))
        expect(len(found) == 1, f"expected one {name} definition")
        match, = found
        start = 1 + text.count("\n", 0, text.index(block) + match.start())
        origins[name] = [start, start + match[0].count("\n")]
        return match[1]

    directive = sections[DIRECTIVES]
    expect(directive.count("<p>") == 4 and directive.count("<emu-note>") == 1
           and "<h1>Directive Prologues and the Use Strict Directive</h1>" in directive
           and "<p>A Directive Prologue may contain more than one Use Strict Directive. "
               "However, an implementation may issue a warning if this occurs.</p>" in directive,
           "unexpected directive prologue clause")
    paragraphs = [select(DIRECTIVES, tag, rf'<p>(A <dfn id="{tag}" .+?)</p>')
                  for tag in ("directive-prologue", "use-strict-directive")]
    mode = sections[PARENT].split('<emu-clause id="sec-isstrict"', 1)[0]
    expect(mode.count("<p>") == 2 and mode.count("<ul>") == 1 and "<h1>Strict Mode Code</h1>" in mode
           and 'Code is interpreted as <dfn>strict mode code</dfn> in the following situations:</p>' in mode
           and '<p>ECMAScript code that is not strict mode code is called <dfn id="non-strict-code">'
               'non-strict code</dfn>.</p>' in mode, "unexpected strict mode code clause")
    body = select(PARENT, "strict-mode", r"<ul>(.*?)</ul>")
    cases = re.findall(r"<li>(.*?)</li>", body, re.S)
    expect(not re.sub(r"<li>.*?</li>", "", body, flags=re.S).strip(), "unexpected strict mode case markup")
    info = parse(*paragraphs, [" ".join(case.split()) for case in cases])
    return "\n\n".join(parts), origins, info
