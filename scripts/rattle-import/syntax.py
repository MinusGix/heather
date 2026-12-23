"""A parser for the part of AnTT that Rattle's x86 model is written in.

It covers types, functions, `do` blocks, tables and proof terms. Anything it
does not know is an error, so nothing is ever dropped without a word."""
import re

TOKEN = re.compile(r"""(?P<space>\s+)|(?P<comment>--[^\n]*)|"(?:[^"\\]|\\.)*"|[(){}\[\];,⦃⦄]|[^\s(){}\[\];,⦃⦄"]+""")
NUMBER = re.compile(r"0x[0-9A-Fa-f]+$|[0-9]+$")
MODIFIERS = {"unfoldable", "abbrev", "instance", "pub", "opaque", "private", "partial"}
RESERVED = {"λ", "let", "in", "do", "elim", "record", "if", "then", "else", "where", "=", ":", "←", "↦", "|", ".",
            "→", "×", "⊎", "data", "module", "use", "open", "unfolding", "unfold"}
# Fixities as their `infix` lines state them. `&&` and `||` have none here. The
# Lean files show the same formulas, and there `&&` binds tighter.
# `∷`, `++`, `×` and `⊎` come from a library without its source here. The proofs
# show how they group: `left _ (left _ …)` goes along a chain of `++`.
INFIX = {"→": (2, "r"), "×": (3, "r"), "⊎": (2.8, "r"), "||": (30, "r"), "&&": (35, "r"), "∷": (67, "r"), "++": (65, "l"),
         "≤": (50, "n"), "<": (50, "n"), "∈": (50, "n"),
         "==": (50, "n"), "!=": (50, "n"), "<ᵇ": (50, "n"), "≤ᵇ": (50, "n"), "↔": (2.5, "n"), "≡": (4, "n"), "≢": (4, "n"),
         "|||": (55, "l"), "^^^": (58, "l"), "&&&": (60, "l"), "+": (65, "l"), "-": (65, "l"), "+++": (65, "l"),
         "*": (70, "l"), "/": (70, "l"), "%": (70, "l"), "<<<": (75, "l"), ">>>": (75, "l"), "^": (75, "r"),
         "#": (95, "n"), "∙": (30, "r"), "∘": (90, "r"), "⧺": (5, "l"), "⸬": (5, "r")}
PREFIX = {"!": 40, "¬": 40, "~~~": 90}
OPEN, CLOSE = {"(": ")", "{": "}", "[": "]", "⦃": "⦄"}, {")", "}", "]", "⦄"}


class Unsupported(Exception):
    pass


class Token:
    __slots__ = ("text", "line", "col", "first", "tight")

    def __init__(self, text, line, col, first, tight):
        self.text, self.line, self.col, self.first, self.tight = text, line, col, first, tight


class Node:
    """An expression. `kind` says which fields it has."""

    def __init__(self, kind, line, **fields):
        self.kind, self.line, self.paren = kind, line, False
        self.__dict__.update(fields)

    def __repr__(self):
        return f"{self.kind}({', '.join(f'{k}={v!r}' for k, v in self.__dict__.items() if k not in ('kind', 'line', 'paren'))})"


class Binder:
    def __init__(self, names, type, mode):
        self.names, self.type, self.mode = names, type, mode


class Decl:
    """A type, or a function with its clauses. `params` come from the sections around it."""

    def __init__(self, kind, name, line, params):
        self.kind, self.name, self.line, self.section = kind, name, line, params
        self.instance = self.abbrev = False
        self.unfolding = []
        self.doc, self.clauses, self.type, self.last = [], [], None, line


def lex(text):
    """The tokens, and the comments by line with whether each stands alone."""
    out, comments = [], {}
    at, line, start, tight, fresh = 0, 1, 0, False, True
    while at < len(text):
        m = TOKEN.match(text, at)
        if not m:
            raise Unsupported(f"line {line}: {text[at:at + 20]!r}")
        s = m.group()
        if m.group("space"):
            if "\n" in s:
                line += s.count("\n")
                start = at + s.rindex("\n") + 1
                fresh = True
            tight = False
        elif m.group("comment"):
            comments[line] = (s[2:].strip(), fresh)
        else:
            out.append(Token(s, line, at - start, fresh, tight))
            fresh, tight = False, True
        at = m.end()
    return out, comments


class Parser:
    def __init__(self, tokens, layout):
        self.t, self.i, self.layout, self.exempt, self.tuples = tokens, 0, [layout], 0, 0

    # The next token, or None where the layout or a closing bracket ends things.
    def peek(self, ahead=0):
        i = self.i + ahead
        if i >= len(self.t):
            return None
        t = self.t[i]
        col = self.layout[-1]
        if t.first and col is not None and t.col <= col and i != self.exempt:
            return None
        return t.text

    def raw(self):
        return self.t[self.i] if self.i < len(self.t) else None

    def line(self):
        return self.t[min(self.i, len(self.t) - 1)].line

    def fail(self, want):
        t = self.raw()
        raise Unsupported(f"line {self.line()}: expected {want}, found {t.text if t else 'the end'}")

    def take(self, want=None):
        t = self.peek()
        if t is None or want is not None and t != want:
            self.fail(want or "more")
        self.i += 1
        return t

    def eat(self, want):
        if self.peek() == want:
            self.i += 1
            return True
        return False

    def bracketed(self, close, parse):
        self.layout.append(None)
        out = parse()
        if self.raw() is None or self.raw().text != close:
            self.fail(close)
        self.i += 1
        self.layout.pop()
        return out

    # --- expressions

    def expr(self):
        return self.infix(0)

    def infix(self, least):
        line = self.line()
        t = self.peek()
        if t in PREFIX:
            self.take()
            left = Node("prefix", line, op=t, arg=self.infix(PREFIX[t]))
        else:
            left = self.application()
        while True:
            op = self.peek()
            if op not in INFIX or INFIX[op][0] < least:
                return left
            power, side = INFIX[op]
            self.take()
            right = self.infix(power + (side != "r"))
            if side == "n" and left.kind == "infix" and not left.paren and INFIX[left.op][0] == power:
                raise Unsupported(f"line {line}: chained {op}")
            left = Node("infix", line, op=op, left=left, right=right)

    def binder_group(self):
        """Whether `(a b : T)` or the like stands here."""
        close = {"(": ")", "{": "}", "⦃": "⦄"}.get(self.peek())
        if not close:
            return False
        k = self.i + 1
        while k < len(self.t) and self.t[k].text not in OPEN and self.t[k].text not in CLOSE and self.t[k].text not in RESERVED:
            k += 1
        return k > self.i + 1 and k < len(self.t) and self.t[k].text == ":"

    def binder(self):
        mode = {"(": "explicit", "{": "implicit", "⦃": "instance"}[self.peek()]
        close = OPEN[self.take()]

        def inside():
            names = []
            while not self.eat(":"):
                names.append(self.take())
            return Binder(names, self.expr(), mode)
        return self.bracketed(close, inside)

    def starts_atom(self):
        t = self.peek()
        if t is None or t in CLOSE or t in INFIX or t in PREFIX or t in (",", ";"):
            return False
        # A block that ends in `;` ends the argument list too.
        if self.i and self.t[self.i - 1].text == ";":
            return False
        # The end of a section, as in `(x ≤ᵇ◌)`.
        if t[-1] == "◌" and t[:-1] in INFIX:
            return False
        return t in ("λ", "do", "elim", "record", "let", "if", "unfold") or t not in RESERVED

    def application(self):
        line = self.line()
        if self.binder_group():
            groups = [self.binder()]
            while self.binder_group():
                groups.append(self.binder())
            kind = "pi" if self.eat("→") else "sigma"
            if kind == "sigma":
                self.take("×")
            return Node(kind, line, binders=groups, result=self.infix(INFIX["→" if kind == "pi" else "×"][0]))
        head = self.atom()
        args = []
        while self.starts_atom():
            t = self.peek()
            if t == "[" and self.arms_here():
                break
            if t in ("{", "⦃"):
                mode = "implicit" if t == "{" else "instance"
                self.take()

                def inside():
                    if len(self.t) > self.i + 1 and self.t[self.i + 1].text == "=":
                        name = self.take()
                        self.take("=")
                        return (mode, name, self.expr())
                    return (mode, None, self.expr())
                args.append(self.bracketed(OPEN[t], inside))
            else:
                args.append(("explicit", None, self.atom()))
        return Node("app", line, head=head, args=args) if args else head

    def arms_here(self):
        """Whether the bracket here holds the arms of an `elim`. `[ ]` with a
        space is an `elim` without arms, `[]` the empty list."""
        if self.i + 1 < len(self.t) and self.t[self.i + 1].text == "]" and not self.t[self.i + 1].tight:
            return True
        depth, k = 0, self.i
        while k < len(self.t):
            t = self.t[k].text
            if t in OPEN:
                depth += 1
            elif t in CLOSE:
                depth -= 1
                if depth == 0:
                    return False
            elif depth == 1 and t in ("↦", "|"):
                return True
            elif depth == 1 and t == ",":
                return False
            k += 1
        return False

    def atom(self):
        line = self.line()
        t = self.peek()
        if t is None:
            self.fail("an expression")
        if t == "λ":
            return self.function()
        if t == "do":
            return self.block()
        if t == "let":
            return self.let()
        if t == "unfold":
            self.take()
            names = []
            while not self.eat("in"):
                names.append(self.take())
            return Node("unfold", line, names=names, body=self.expr())
        if t == "if":
            self.take()
            cond = self.expr()
            self.take("then")
            yes = self.expr()
            self.take("else")
            return Node("if", line, cond=cond, yes=yes, no=self.expr())
        if t == "elim":
            self.take()
            if self.peek() == "[":
                # A function that takes its argument apart.
                self.take()
                value = Node("name", line, text="case")
                body = Node("elim", line, value=value, arms=self.bracketed("]", self.arms))
                return Node("lambda", line, binders=[(["case"], None)], body=body)
            value = self.application()
            # The type of the result, which Heather works out by itself.
            motive = None
            if value.kind == "app" and len(value.args) > 1 and value.args[-2][2].kind == "name" and value.args[-2][2].text == "as":
                motive, value.args = value.args[-1][2], value.args[:-2]
                value = value if value.args else value.head
            self.take("[")
            return self.fields(Node("elim", line, value=value, arms=self.bracketed("]", self.arms)))
        if t == "record":
            self.take()
            base = None if self.peek() == "{" else self.atom()
            self.take("{")
            return Node("record", line, base=base, fields=self.bracketed("}", self.record_fields))
        if t == "(":
            self.take()
            x = self.bracketed(")", self.parens)
            x.paren = True
            return self.fields(x)
        if t == "[":
            self.take()
            return self.fields(Node("list", line, items=self.bracketed("]", lambda: self.items("]"))))
        if t in CLOSE or t in RESERVED or t in INFIX or t in OPEN:
            self.fail("an expression")
        self.take()
        return Node("number" if NUMBER.match(t) else "name", line, text=t)

    def fields(self, x):
        while (t := self.raw()) and t.tight and t.text.startswith(".") and len(t.text) > 1:
            self.i += 1
            for part in t.text[1:].split("."):
                x = Node("project", t.line, value=x, field=part)
        return x

    def items(self, close):
        out = []
        while self.raw() and self.raw().text != close:
            line = self.line()
            # A rule that is used from right to left.
            out.append(Node("action", line, value=self.expr()) if self.eat("←") else self.expr())
            if not self.eat(","):
                break
        return out

    def parens(self):
        line = self.line()
        t = self.peek()
        if t and t.startswith("◌") and not t.endswith("◌") and t[1:] in INFIX:
            self.take()
            return Node("section", line, op=t[1:], left=None, right=self.expr())
        if self.raw().text == ")":
            self.fail("an expression")
        xs = self.items(")")
        t = self.peek()
        if t and t.endswith("◌") and t[:-1] in INFIX and len(xs) == 1:
            self.take()
            return Node("section", line, op=t[:-1], left=xs[0], right=None)
        return xs[0] if len(xs) == 1 else Node("tuple", line, items=xs)

    def function(self):
        line = self.line()
        self.take("λ")
        binders, names, parts = [], [], []
        while True:
            if self.binder_group():
                binders += [([n], None) for n in names]
                names = []
                b = self.binder()
                binders.append((b.names, b.type))
                if self.eat("."):
                    break
                continue
            if self.peek() == "(":
                # `λ (a, b). …` takes a tuple apart.
                self.tuples += 1
                name = f"tuple{self.tuples}"
                parts.append((name, self.atom()))
                names.append(name)
                if self.eat("."):
                    break
                continue
            t = self.take()
            if t.endswith(".") and len(t) > 1:
                names.append(t[:-1])
                break
            if t == ".":
                break
            names.append(t)
        binders += [([n], None) for n in names]
        body = self.expr()
        for name, pattern in reversed(parts):
            body = Node("let", line, name=pattern, type=None, value=Node("name", line, text=name), body=body)
        return Node("lambda", line, binders=binders, body=body)

    def binding(self):
        self.take("let")
        name = self.atom() if self.peek() == "(" else self.take()
        type = self.expr() if self.eat(":") else None
        self.take("=")
        return name, type, self.expr()

    def let(self):
        line = self.line()
        name, type, value = self.binding()
        self.take("in")
        return Node("let", line, name=name, type=type, value=value, body=self.expr())

    def arms(self):
        out = []
        self.eat("|")
        while self.raw().text != "]":
            line = self.line()
            pattern = self.expr()
            self.take("↦")
            out.append((pattern, self.expr(), line))
            if not self.eat("|"):
                break
        return out

    def record_fields(self):
        out = []
        while self.raw().text != "}":
            line = self.line()
            name = self.take()
            self.take("=")
            out.append((name, self.expr(), line))
            # A block that ends in `;` has taken the separator with it.
            if not self.eat(";") and self.t[self.i - 1].text != ";":
                break
        return out

    def block(self):
        line = self.line()
        self.take("do")
        first = self.raw()
        if first is None:
            self.fail("a statement")
        col = first.col
        self.layout.append(col)
        out = []
        while True:
            self.exempt = self.i
            out.append(self.statement())
            t = self.raw()
            if t and t.text == ";":
                self.i += 1
                t = self.raw()
                if t is None or t.text in CLOSE or t.first and t.col < col:
                    break
                continue
            if t and t.first and t.col == col and t.text not in CLOSE and t.text != "where":
                continue
            break
        self.layout.pop()
        return Node("do", line, body=out)

    def statement(self):
        line = self.line()
        if self.peek() == "let":
            name, type, value = self.binding()
            if self.eat("in"):
                return Node("run", line, value=Node("let", line, name=name, type=type, value=value, body=self.expr()))
            return Node("set", line, name=name, type=type, value=value)
        if self.binder_group():
            k, depth = self.i, 0
            while depth or k == self.i:
                depth += (self.t[k].text in OPEN) - (self.t[k].text in CLOSE)
                k += 1
            if k < len(self.t) and self.t[k].text == "←":
                b = self.binder()
                self.take("←")
                return Node("bind", line, pattern=Node("name", line, text=b.names[0]), type=b.type, value=self.expr())
        x = self.expr()
        if self.eat("←"):
            return Node("bind", line, pattern=x, type=None, value=self.expr())
        return Node("run", line, value=x)


class Source:
    """The declarations of one file, with its `use` lists."""

    def __init__(self, name, text):
        self.name = name
        self.tokens, self.comments = lex(text)
        self.scope, self.modules, self.reexports, self.decls, self.skipped = {}, {}, [], [], []
        self.header, self.rulesets = [], {}
        first = self.tokens[0].line if self.tokens else 0
        for line in sorted(self.comments):
            if line < first:
                self.header.append(self.comments[line][0])
        self.group(self.tokens, 0, [])

    def group(self, tokens, col, params):
        starts = [k for k, t in enumerate(tokens) if t.first and t.col == col and t.text not in CLOSE]
        for a, b in zip(starts, starts[1:] + [len(tokens)]):
            self.item(tokens[a:b], col, params)

    def item(self, toks, col, params):
        p = Parser(toks, col)
        mods = set()
        while p.peek() in MODIFIERS:
            mods.add(p.take())
        t = p.peek()
        if t == "use":
            return self.use([x.text for x in toks[p.i + 1:]], "pub" in mods)
        if t in ("mod", "infix", "infixl", "infixr"):
            return None
        if t == "unfolding":
            # It stands between a signature and the clauses.
            self.decls[-1].unfolding += [x.text for x in toks[p.i + 1:]]
            return None
        if t == "module":
            p.take()
            if p.take() != "_":
                return self.skipped.append((toks[0].line, "module"))
            groups = []
            while p.peek() != "where":
                groups.append(p.binder())
            p.take("where")
            rest = toks[p.i:]
            return self.group(rest, rest[0].col, params + groups) if rest else None
        if t == "ruleset":
            p.take()
            name = p.take()
            p.take("=")
            self.rulesets[name] = p.expr()
            return None
        try:
            if t in ("data", "record"):
                d = self.type(p, params)
            else:
                d = self.function(p, params, toks)
        except Unsupported as e:
            name = next((x.text for x in toks if x.text not in MODIFIERS and x.text not in ("data", "record")), "?")
            return self.skipped.append((toks[0].line, name, str(e)))
        if d:
            d.instance, d.abbrev = "instance" in mods, "abbrev" in mods
            d.doc = self.above(d.line)
            d.last = toks[-1].line
            self.decls.append(d)

    def above(self, line):
        out = []
        while (c := self.comments.get(line - 1)) and c[1]:
            out.append(c[0])
            line -= 1
        return out[::-1]

    def type(self, p, params):
        kind, line = p.take(), p.line()
        d = Decl(kind, p.take(), line, params)
        d.params = []
        while p.peek() != ":":
            d.params.append(p.binder())
        p.take(":")
        d.type = p.expr()
        p.take("where")
        d.members, d.opened = [], []
        rest = p.t[p.i:]
        if not rest:
            return d
        col = rest[0].col
        starts = [k for k, t in enumerate(rest) if t.first and t.col == col]
        for a, b in zip(starts, starts[1:] + [len(rest)]):
            q = Parser(rest[a:b], col)
            line = q.line()
            q.eat("pub")
            if q.eat("open"):
                d.opened.append(q.take())
                q.take("use")
                q.take("*")
                continue
            names = []
            while not q.eat(":"):
                names.append(q.take())
            type = q.expr()
            if q.raw():
                q.fail("the end of a member")
            d.members.append((names, type, line))
        return d

    def function(self, p, params, toks):
        line = p.line()
        head = p.expr()
        if p.eat(":"):
            if head.kind != "name":
                raise Unsupported(f"line {line}: signature")
            d = Decl("def", head.text, line, params)
            d.type = p.expr()
            if p.raw():
                p.fail("the end of a signature")
            return d
        p.take("=")
        name, patterns = self.clause_head(head)
        body = p.expr()
        where = None
        if p.eat("where"):
            rest = toks[p.i:]
            where = Source.__new__(Source)
            where.name, where.comments, where.tokens = self.name, self.comments, rest
            where.scope, where.modules, where.reexports, where.decls, where.skipped = {}, {}, [], [], []
            where.group(rest, rest[0].col, [])
            if where.skipped:
                raise Unsupported(f"line {where.skipped[0]}")
        elif p.raw():
            p.fail("the end of a clause")
        owner = self.decls[-1] if self.decls else None
        if owner is None or owner.name != name:
            raise Unsupported(f"line {line}: a clause of {name} without its signature")
        owner.clauses.append((patterns, body, where, line))
        owner.last = toks[-1].line
        return None

    @staticmethod
    def clause_head(x):
        if x.kind == "name":
            return x.text, []
        if x.kind == "app" and x.head.kind == "name":
            return x.head.text, x.args
        explicit = lambda *xs: [("explicit", None, y) for y in xs]
        if x.kind == "infix":
            return f"◌{x.op}◌", explicit(x.left, x.right)
        if x.kind == "prefix":
            return f"{x.op}◌", explicit(x.arg)
        if x.kind == "if":
            return "if◌then◌else◌", explicit(x.cond, x.yes, x.no)
        raise Unsupported(f"line {x.line}: clause head {x.kind}")

    def use(self, words, public):
        """`scope` maps a name to everything it was imported as. One name can
        stand for constructors of several types; the expected type decides."""
        path = words[0]
        if words[1:2] == ["as"]:
            self.modules[words[2]] = path
            return
        if len(words) == 1:
            if path.endswith(".*"):
                self.reexports.append((path[:-2], "*", None))
            else:
                self.modules[path.split(".")[-1]] = path
            return
        path, i = path[:-1], 2
        while words[i] != "}":
            if words[i] == ",":
                i += 1
                continue
            if words[i] == "[":
                old = new = "[]"
                i += 2
            elif words[i + 1] == "as":
                old, new = words[i], words[i + 2]
                i += 3
            else:
                old = new = words[i]
                i += 1
            self.scope.setdefault(new, []).append((path, old))
            if public:
                self.reexports.append((path, old, new))
