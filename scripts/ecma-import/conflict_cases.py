"""Generate declaration-conflict tests from grammar derivations.

The categories suggest predictions to check. A case must prove its
source, goal and all three outcomes before an engine comparison is reported.
"""
from dataclasses import dataclass
from itertools import product
import json

from parameter_cases import Identifier
from probe_results import bit
from source_terms import Fragment, Tree, make, name

OK, ERROR, FUNCTIONS, CATCH, REPAIR = "clean", "conflict", "functions", "catch", "repair"
POLICIES = ("core", "web", "amended")
GOALS = {"Enumerate": "function", "Iterate": "function", "Await": "async function"}
FLAVORS = {"Ordinary": (), "Generator": ("*",), "Asynchronous": ("async",), "AsyncGenerator": ("async", "*")}
KINDS = {"function": ("HoistFunction", "NamedFunction", "Function"),
         "generator": ("HoistGenerator", "NamedGenerator", "Generator"),
         "async": ("HoistAsync", "NamedAsync", "AsyncFunction"),
         "async_generator": ("HoistAsyncGen", "NamedAsyncGen", "AsyncGenerator")}
ZERO = Fragment("Expression", ("0",))
ARRAY = Fragment("AssignmentExpression", ("[", "]"))
INIT = Fragment("Initializer", ("=", "[", "]"))
TAIL = Fragment("ClassTail", ("{", "}"))
SPELLINGS = ("x", r"\u0078", r"\u{078}", "y")


def strict_tokens(strict):
    return ('"use strict"', ";") if strict else ()


def header(kind, flavor, args, body):
    """Wrapper syntax. Heather independently assembles the same tokens."""
    prefix = FLAVORS[flavor]
    if kind == "Regular":
        parts = tuple(t for t in ("async", "function", "*") if t == "function" or t in prefix)
        return (*parts, "f", "(", *args, ")", "{", *body, "}")
    if kind in ("Method", "Setter"):
        mods = ("set",) if kind == "Setter" else prefix
        return ("(", "{", *mods, "m", "(", *args, ")", "{", *body, "}", "}", ")", ";")
    if kind in ("Arrow", "Bare", "Covered"):
        start = ("async",) if kind == "Bare" else ()
        return (*start, *args, "=>", "{", *body, "}", ";")
    raise ValueError(f"unsupported function form {kind}")


@dataclass(frozen=True)
class Case:
    rule: str
    args: tuple[Tree, ...]
    category: str
    strict: bool = False
    mode: str = ""
    flavor: str = "Ordinary"
    local: bool = False

    def __post_init__(self):
        if self.category not in (OK, ERROR, FUNCTIONS, CATCH, REPAIR):
            raise ValueError(f"unknown prediction {self.category}")
        if self.rule == "each" and self.mode not in GOALS:
            raise ValueError("unknown iteration kind")
        if self.rule == "function":
            if self.mode not in ("Regular", "Method", "Arrow", "Bare", "Setter", "Covered"):
                raise ValueError("unknown function head")
            if self.flavor not in FLAVORS or (self.mode not in ("Regular", "Method") and self.flavor != "Ordinary"):
                raise ValueError("unknown or inapplicable function flavor")
        if self.rule not in ("function", "each") and self.mode:
            raise ValueError("unexpected mode")
        if self.rule != "function" and (self.flavor != "Ordinary" or self.local):
            raise ValueError("unexpected function context")
        if self.rule in ("class_body", "module_items") and self.strict:
            raise ValueError("inherent strict mode")

    def tokens(self):
        args = self.args
        if self.rule == "block":
            return make("NonemptyBlock", *args).tokens
        if self.rule == "cases":
            return make("On", ZERO, *args).tokens
        if self.rule == "top" or self.rule == "module_items":
            xs, = args
            return xs.tokens
        if self.rule == "class_body":
            xs, = args
            return ("class", "C", "{", "static", "{", *xs.tokens, "}", "}")
        if self.rule == "handler":
            return make("TryCatch", make("EmptyBlock"), make("CatchWith", *args)).tokens
        if self.rule == "classic":
            return make("ForLex", *args).tokens
        if self.rule == "each":
            declaration, body = args
            tag = {"Enumerate": "LexIn", "Iterate": "LexOf", "Await": "AwaitLexOf"}[self.mode]
            return make(tag, declaration, ZERO if self.mode == "Enumerate" else ARRAY, body).tokens
        if self.rule == "function":
            ps, stmt = args
            return header(self.mode, self.flavor, ps.tokens, (*strict_tokens(self.local), *stmt.tokens))
        raise ValueError(f"unknown case {self.rule}")

    def input(self):
        goal = "module" if self.rule == "module_items" else GOALS[self.mode] if self.rule == "each" else "function"
        return goal, " ".join((*strict_tokens(self.strict), *self.tokens()))

    def __str__(self):
        return json.dumps(self.input())

    def sample(self, names):
        values = [names[arg] for arg in self.args]
        options = [] if self.rule in ("class_body", "module_items") else [bit(self.strict)]
        if self.rule == "function":
            options.append(bit(self.local))
            first = self.flavor + ", " if self.mode in ("Regular", "Method") else ""
            values[0] = f"{self.mode}({first}{values[0]})"
        if self.rule == "each":
            options.append(self.mode)
        return self.rule + "(" + ", ".join(options + values) + ")"

    def proposed(self, policy):
        if policy not in POLICIES:
            raise ValueError("expected a scope policy")
        if self.category == REPAIR:
            return policy != "amended"
        if self.category in (FUNCTIONS, CATCH):
            return policy != "core"
        return self.category == OK


def array(*words):
    def element(word):
        return make("AtIndex", make("NameElement", make("PlainBinding", name(word))))
    head, *rest = words
    seq = make("OneElement", element(head))
    for word in rest:
        seq = make("AddElement", seq, element(word))
    return make("ArrayPattern", make("Elements", seq))


def hoist(kind, word, formals=None):
    flavor, tag, body = KINDS[kind]
    b = make("Function", make("EmptyBody"))
    if body != "Function":
        b = make(body, b)
    return make(flavor, make(tag, name(word), make("NoFormals") if formals is None else formals, b))


def lexical(kind, word):
    if kind == "array":
        return let(make("LexPattern", array(*word), INIT))
    if kind == "let":
        return let(make("LexName", name(word)))
    if kind == "const":
        return make("LexDecl", make("Const"), make("OneBinding", make("LexInit", name(word), INIT)))
    raise ValueError(f"unsupported lexical declaration {kind}")


def let(binding):
    return make("LexDecl", make("Let"), make("OneBinding", binding))


def variable(word):
    return make("AsVariable", make("VarStatement", make("OneVariable", make("VarName", name(word)))))


def item(kind, word):
    if kind == "var":
        return make("Stmt", variable(word))
    if kind == "if":
        return make("Stmt", make("AsIf", make("IfElse", ZERO, variable("z"), variable(word))))
    if kind == "inner":
        return make("Stmt", make("AsBlock", make("Braces", block(item("let", word)))))
    if kind == "class":
        d = make("DeclareClass", make("NamedClass", name(word), TAIL))
    elif kind in KINDS:
        d = make("DeclareHoistable", hoist(kind, word))
    else:
        d = make("DeclareLexical", lexical(kind, word))
    return make("Decl", d)


def body(*items):
    first, *more = items
    tree = make("One", first)
    for x in more:
        tree = make("Add", tree, x)
    return tree


def block(*items):
    return make("NonemptyBlock", body(*items))


def switch(left, right, side):
    def case(i):
        return make("OneCase", make("Case", ZERO, body(i)))
    if side:
        return make("DefaultFirst", make("Default", body(left)), case(right))
    return make("DefaultLast", case(left), make("Default", body(right)))


DECLS = ("var", "let", "const", "class", *KINDS)


def pairs():
    for i, (k, l) in enumerate(product(DECLS, repeat=2)):
        first = item(k, "x")
        for word in (SPELLINGS[i % 3], "y"):
            second = item(l, word)
            same = Identifier(word).value() == "x"
            xs = body(first, second)
            error = same and not (k == l == "var")
            both = k == l == "function"
            for strict in (False, True):
                answer = FUNCTIONS if error and both and not strict else ERROR if error else OK
                yield Case("block", (xs,), answer, strict)
                # Place default before and after a case with the same lexical scope.
                if same or k == l:
                    yield Case("cases", (switch(first, second, i % 2),), answer, strict)
            hoisted = {"var", *KINDS}
            top = ERROR if same and not (k in hoisted and l in hoisted) else OK
            yield Case("top", (xs,), top)
            if same or k == l:
                yield Case("class_body", (xs,), top)
    for word in SPELLINGS:
        extra = item("let", word)
        fn = item("function", "x")
        target = FUNCTIONS if word == "y" else ERROR
        yield Case("block", (body(fn, extra, fn),), target)
        yield Case("cases", (make("DefaultBetween", make("OneCase", make("Case", ZERO, body(fn))),
                                  make("Default", body(extra)), make("OneCase", make("Case", ZERO, body(fn)))),), target)
        yield Case("block", (body(extra, item("if", "x")),), OK if word == "y" else ERROR)
        yield Case("block", (body(extra, item("inner", "x")),), OK)


def handlers():
    for head, kind, word, strict in product(("name", "array", "repeat"), ("var", "if", "let", "function", "inner"),
                                            (r"\u0078", "y"), (False, True)):
        if head == "name":
            param = make("CatchName", name("x"))
        else:
            arr = array("x") if head == "array" else array("x", r"\u{078}")
            param = make("CatchPattern", arr)
        category = OK
        if head == "repeat":
            category = ERROR
        elif kind != "inner" and word != "y":
            category = CATCH if head == "name" and kind in ("var", "if") else ERROR
        yield Case("handler", (param, block(item(kind, word))), category, strict)


def loops():
    for shape, kind, word in product(("name", "array", "repeat"), ("var", "if", "let", "function"),
                                     (r"\u{078}", "y")):
        statement = make("AsBlock", make("Braces", block(item(kind, word))))
        category = ERROR if shape == "repeat" or (kind in ("var", "if") and word != "y") else OK
        if shape == "name":
            binding = make("ForName", name("x"))
            start = lexical("let", "x")
        else:
            names = ("x",) if shape == "array" else ("x", r"\u0078")
            binding = make("ForPattern", array(*names))
            start = lexical("array", names)
        yield Case("classic", (start, statement), category)
        for mode in GOALS:
            d = make("ForDecl", make("Const" if mode == "Iterate" else "Let"), binding)
            yield Case("each", (d, statement), category, mode=mode)


def formal(x):
    return make("Formal", make("NameElement", make("PlainBinding", name(x))))


def params(shape):
    if shape == "name":
        return make("Formals", make("OneFormal", formal("x")))
    if shape == "simple":
        return make("Formals", make("AddFormal", make("OneFormal", formal("x")), formal(r"\u0078")))
    pattern = make("OneFormal", make("Formal", make("PatternElement", array("x"))))
    if shape == "pattern":
        return make("Formals", pattern)
    if shape == "rest":
        return make("FormalsRest", pattern, make("FinalParameter", make("RestName", name(r"\u0078"))))
    if shape in ("pair", "comma"):
        tag = "CommaFormals" if shape == "comma" else "Formals"
        return make(tag, make("AddFormal", pattern, formal(r"\u{078}")))
    raise ValueError(f"unsupported parameter shape {shape}")


def functions():
    for flavor, shape in product(FLAVORS, ("name", "pattern", "simple", "pair", "comma", "rest")):
        for strict, local in ((False, False), (True, False), (False, True)):
            for kind, word in (("var", "x"), ("let", r"\u0078"), ("const", "y"), ("function", "x")):
                strict_bad = (strict or local) and shape in ("simple", "pair", "comma", "rest")
                directive = local and shape not in ("name", "simple")
                category = REPAIR if shape in ("comma", "rest") else OK
                if kind == "let" or strict_bad or directive or shape == "pair":
                    category = ERROR
                yield Case("function", (params(shape), item(kind, word)), category, strict, "Regular", flavor, local)
    # Test these forms with a single parameter. Use both names and
    # patterns where the grammar permits, with a separate bare case.
    heads = []
    for shape in ("name", "pattern"):
        ps = make("Unique", params(shape))
        parens = make("Parens", ps)
        heads.extend(("Method", k, ps) for k in FLAVORS)
        heads.append(("Arrow", "Ordinary", make("ArrowGroup", parens)))
        heads.append(("Covered", "Ordinary", make("RefinedCall", make("AsyncHead", parens))))
        param = params(shape).args[0].args[0]
        heads.append(("Setter", "Ordinary", make("SetParameter", param)))
    heads.append(("Arrow", "Ordinary", make("ShortArrow", name("x"))))
    heads.append(("Bare", "Ordinary", make("AsyncId", name("x"))))
    for (mode, flavor, ps), kind in product(heads, ("var", "let", "function", "class", "inner")):
        category = ERROR if kind in ("let", "class") else OK
        yield Case("function", (ps, item(kind, r"\u0078")), category, mode=mode, flavor=flavor)


def modules():
    # Keep all programs self-contained. No unresolved imports, side
    # effects, duplicate exported names or throwing initializers.
    for i, (k, l) in enumerate(product(DECLS, repeat=2)):
        spellings = (("x", SPELLINGS[i % 3]), ("x", "y"))
        # Swap the exact same two declarations. This distinguishes
        # order dependence from the handling of equivalent spellings.
        if (k in KINDS and l == "var") or (l in KINDS and k == "var"):
            spellings = product(SPELLINGS, repeat=2)
        for a, b in spellings:
            left, right = make("Local", item(k, a)), make("Local", item(l, b))
            both = make("AddModuleItem", make("OneModuleItem", left), right)
            duplicate = Identifier(a).value() == Identifier(b).value() and not k == l == "var"
            yield Case("module_items", (both,), ERROR if duplicate else OK)
    for k, l, word in product(("var", "let", "function"), ("function", "class", "expression", "anonymous"),
                              (r"\u0078", "y")):
        left = make("Local", item(k, "x"))
        if l == "function":
            exported = make("DefaultHoistable", hoist("function", word))
        elif l == "class":
            exported = make("DefaultClass", make("NamedClass", name(word), TAIL))
        else:
            if word == "y":
                continue
            exported = (make("DefaultExpression", ARRAY) if l == "expression"
                        else make("DefaultClass", make("UnnamedClass", TAIL)))
        both = make("AddModuleItem", make("OneModuleItem", left), make("Export", exported))
        duplicate = l in ("function", "class") and word != "y"
        yield Case("module_items", (both,), ERROR if duplicate else OK)


def cases(module=False):
    inputs = list(modules()) if module else [*pairs(), *handlers(), *loops(), *functions()]
    if len({c.input() for c in inputs}) != len(inputs):
        raise ValueError("duplicate declaration conflict input")
    return inputs
