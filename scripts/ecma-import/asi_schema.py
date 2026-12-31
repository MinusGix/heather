"""Read the normative insertion rules, comment prose and lexical tables.

The parser identifies an offending or restricted token using its current
goal and supplies the exact intervening trivia. No parser is guessed from
the token spelling. In particular `[` may legally continue an expression.
"""
from dataclasses import dataclass
import re

import syntax_grammar


INSERT = "sec-rules-of-automatic-semicolon-insertion"
LINES = "sec-line-terminators"
COMMENTS = "sec-comments"
PROSE = {INSERT: None, LINES: None, COMMENTS: None}
TABLE = "table-line-terminator-code-points"
STATEMENT = "ExpressionStatement"
SHAPES = {
    STATEMENT: ("[lookahead ∉ { `{`, `function`, `async` [no LineTerminator here] `function`, `class`, `let` `[` }] "
                "Expression[+In, ?Yield, ?Await] `;`",),
    "LineTerminator": ("<LF>", "<CR>", "<LS>", "<PS>"),
    "LineTerminatorSequence": ("<LF>", "<CR> [lookahead != <LF>]", "<LS>", "<PS>", "<CR> <LF>"),
    "Comment": ("MultiLineComment", "SingleLineComment"),
    "MultiLineComment": ("`/*` MultiLineCommentChars? `*/`",),
    "MultiLineCommentChars": ("MultiLineNotAsteriskChar MultiLineCommentChars?", "`*` PostAsteriskCommentChars?"),
    "PostAsteriskCommentChars": ("MultiLineNotForwardSlashOrAsteriskChar MultiLineCommentChars?",
                                 "`*` PostAsteriskCommentChars?"),
    "MultiLineNotAsteriskChar": ("SourceCharacter but not `*`",),
    "MultiLineNotForwardSlashOrAsteriskChar": ("SourceCharacter but not one of `/` or `*`",),
    "SingleLineComment": ("`//` SingleLineCommentChars?",),
    "SingleLineCommentChars": ("SingleLineCommentChar SingleLineCommentChars?",),
    "SingleLineCommentChar": ("SourceCharacter but not LineTerminator",),
}


def definition(node):
    return node + ("[Yield, Await] :" if node == STATEMENT else " ::")


def validate(grammar):
    # The extractor uses a set for both kinds of negative lookahead.
    source = (grammar.replace("[lookahead <! {<LF>}]", "[lookahead != <LF>]")
              .replace("[lookahead <! {`{`, `function`", "[lookahead ∉ { `{`, `function`")
              .replace("`let` `[`}] Expression", "`let` `[` }] Expression")
              .replace("SourceCharacter but not `/` `*`", "SourceCharacter but not one of `/` or `*`"))
    # ESMeta includes the HTML-like Annex B replacements in the same
    # file. Only set aside these two complete, known alternatives.
    for annex in (
        "Comment ::\n  MultiLineComment\n  SingleLineComment\n  SingleLineHTMLOpenComment\n"
        "  SingleLineHTMLCloseComment\n  SingleLineDelimitedComment",
        "MultiLineComment ::\n  `/*` FirstCommentLine? LineTerminator MultiLineCommentChars? `*/` HTMLCloseComment?",
    ):
        source = source.replace("\n\n" + annex + "\n\n", "\n\n", 1)
    syntax_grammar.definitions(enumerate(source.splitlines(), 1), SHAPES, definition)


@dataclass(frozen=True)
class Rules:
    terms: tuple[int, ...]
    offending: tuple[str, ...]
    alternatives: str
    exceptions: str


# The three rules and the override are normative. The following note
# listing specific restricted productions differs between editions.
TEMPLATE = (
    '<h1>Rules of Automatic Semicolon Insertion</h1> <p>In the following rules, “token” means the actual '
    'recognized lexical token determined using the current lexical goal symbol as described in clause '
    '<emu-xref href="#sec-ecmascript-language-lexical-grammar"></emu-xref>.</p> <p>There are three basic '
    'rules of semicolon insertion:</p> <ol> <li> <p>When, as the source text is parsed from left to right, '
    'a token (called the <em>offending token</em>) is encountered that is not allowed by any production of '
    'the grammar, then a semicolon is automatically inserted before the offending token if {quantifier} of '
    'the following conditions is true:</p> <ul> {conditions} </ul> </li> <li> When, as the source text is '
    'parsed from left to right, the end of the input stream of tokens is encountered and the parser is '
    'unable to parse the input token stream as a single instance of the goal nonterminal, then a semicolon '
    'is automatically inserted at the end of the input stream. </li> <li> When, as the source text is '
    'parsed from left to right, a token is encountered that is allowed by some production of the grammar, '
    'but the production is a <em>restricted production</em> and the token would be the first token for a '
    'terminal or nonterminal immediately following the annotation “[no |LineTerminator| here]” within the '
    'restricted production (and therefore such a token is called a restricted token), and the restricted '
    'token is separated from the previous token by at least one |LineTerminator|, then a semicolon is '
    'automatically inserted before the restricted token. </li> </ol> <p>However, there is an additional '
    'overriding condition on the preceding rules: a semicolon is never inserted automatically if the '
    'semicolon would then be parsed as an empty statement {join} if that semicolon would become one of the '
    'two semicolons in the header of a `for` statement (see <emu-xref '
    'href="#sec-for-statement"></emu-xref>).</p>'
)
CONDITIONS = {
    "The offending token is separated from the previous token by at least one |LineTerminator|.": "newline",
    "The offending token is `}`.": "brace",
    'The previous token is `)` and the inserted semicolon would then be parsed as the terminating '
    'semicolon of a do-while statement (<emu-xref href="#sec-do-while-statement"></emu-xref>).': "loop",
}
COMMENT_RULES = (
    '<h1>Comments</h1> <p>Comments can be either single or multi-line. Multi-line comments cannot '
    'nest.</p> <p>Because a single-line comment can contain any Unicode code point except a '
    '|LineTerminator| code point, and because of the general rule that a token is always as long as '
    'possible, a single-line comment always consists of all code points from the `//` marker to the end of '
    'the line. However, the |LineTerminator| at the end of the line is not considered to be part of the '
    'single-line comment; it is recognized separately by the lexical grammar and becomes part of the '
    'stream of input elements for the syntactic grammar. This point is very important, because it implies '
    'that the presence or absence of single-line comments does not affect the process of automatic '
    'semicolon insertion (see <emu-xref href="#sec-automatic-semicolon-insertion"></emu-xref>).</p> '
    '<p>Comments behave like white space and are discarded except that, if a |MultiLineComment| contains a '
    'line terminator code point, then the entire comment is considered to be a |LineTerminator| for '
    'purposes of parsing by the syntactic grammar.</p> <h2>Syntax</h2>'
)
EXCLUSIVE = ('Only the Unicode code points in <emu-xref href="#table-line-terminator-code-points"></emu-xref> '
             'are treated as line terminators. Other new line or line breaking Unicode code points are not treated '
             'as line terminators but are treated as white space if they meet the requirements listed in '
             '<emu-xref href="#table-white-space-code-points"></emu-xref>.')
REPORTING = (" The sequence &lt;CR>&lt;LF> is commonly used as a line terminator. It should be considered a "
             "single |SourceCharacter| for the purpose of reporting line numbers.")


def normalize(text):
    return " ".join(text.split())


def parse(rules, points):
    pattern = (re.escape(TEMPLATE)
               .replace(re.escape("{quantifier}"), "(one or more|all)")
               .replace(re.escape("{conditions}"), "(.+?)")
               .replace(re.escape("{join}"), "(or|and)"))
    match = re.fullmatch(pattern, normalize(rules))
    if not match:
        raise ValueError("unexpected automatic semicolon insertion rules")
    quantifier, items, join = match.groups()
    conditions = re.findall("<li> (.*?) </li>", items)
    if (" ".join(f"<li> {item} </li>" for item in conditions) != items
            or sorted(conditions) != sorted(CONDITIONS)):
        raise ValueError("changed or missing offending token condition")
    terms = SHAPES["LineTerminator"]
    if (set(points) != set(terms)
            or not all(re.fullmatch(r"`U\+[0-9A-F]{4}`", p) for p in points.values())
            or len(set(points.values())) != len(terms)):
        raise ValueError("expected one code point for each LineTerminator")
    return Rules(tuple(int(points[term][3:-1], 16) for term in terms),
                 tuple(CONDITIONS[c] for c in conditions),
                 "||" if quantifier == "one or more" else "&&",
                 "||" if join == "or" else "&&")


def source(text):
    from source import clauses, table

    sections = clauses(text, PROSE)
    # Scope comment productions to the main clause, avoiding the Annex B
    # replacements. Both lexical clauses are already part of the excerpt.
    blocks, origins = syntax_grammar.source(text, {STATEMENT: SHAPES[STATEMENT]}, definition)
    statement, = blocks
    for clause in (COMMENTS, LINES):
        section = sections[clause]
        shapes = {n: v for n, v in SHAPES.items()
                  if n != STATEMENT and n.startswith("LineTerminator") == (clause == LINES)}
        _, lines = syntax_grammar.source(section, shapes, definition)
        offset = text.count("\n", 0, text.index(section))
        origins.update({n: [offset + i for i in rows] for n, rows in lines.items()})

    def span(clause, name, fragment):
        if sections[clause].count(fragment) != 1:
            raise ValueError(f"missing or duplicate {name} in {clause}")
        start = text.index(sections[clause]) + sections[clause].index(fragment)
        line = 1 + text.count("\n", 0, start)
        origins[name] = [line, line + fragment.count("\n")]

    rules = sections[INSERT]
    first, sep, note = rules.partition("<emu-note>")
    if not sep or note.partition("</emu-note>")[2].strip() != "</emu-clause>" or "<emu-note>" in note:
        raise ValueError("expected the restricted production note after the insertion rules")
    body = first.split(">", 1)[1].strip()
    span(INSERT, "insertion", body)

    comments = sections[COMMENTS]
    before, sep, _ = comments.partition('<emu-grammar type="definition">')
    prose = before.split(">", 1)[1].strip()
    if not sep or normalize(prose) != COMMENT_RULES or comments.count("<p>") != 4:
        raise ValueError("unexpected handling of line terminators in comments")
    span(COMMENTS, "comments", prose)

    lines = sections[LINES]
    cells = table(lines, TABLE)
    span(LINES, "terminators", cells)
    after = lines.split(cells, 1)[1].split("<h2>", 1)[0].strip()
    if after not in (f"<p>{EXCLUSIVE}</p>", f"<p>{EXCLUSIVE}{REPORTING}</p>"):
        raise ValueError("expected the exclusive LineTerminator code point table")
    return statement, origins, parse(body, syntax_grammar.code_points(lines, "line-terminator"))
