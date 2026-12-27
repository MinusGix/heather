"""Print Rattle's x86 model, read by syntax.py, as Heather.

Files, types, constructors, fields and functions keep their upstream names and
order. A construct without a faithful Heather form raises Unsupported, so a
missing piece stops the translation instead of changing the model."""
import os
import re

import syntax
from syntax import Node, Unsupported

SUBTREES = ["x86/antt", "x86/example", "x86-user/antt", "third_party/xed/x86/antt", "third_party/lean4/x86/antt",
            "third_party/cephes/x86/antt"]
# Modules written by hand under lib/x86, and what their names mean here.
BY_HAND = {"X86.Init", "X86.Init.Basic", "X86.Std.Nat", "X86.Std.Int", "X86.Std.BitVec", "X86.Std.Fin", "X86.Std.Empty",
           "X86.Base.Prelude"}
BASIC, BITS = "x86::Init::Basic", "x86::Std::BitVec"
TYPES = {"Nat": ("Nat", None), "ℕ": ("Nat", None), "Bool": ("Bool", None), "Int": ("Int", None),
         "List": ("List", "<"), "Option": ("Option", "<"), "BitVec": ("BitVec", "("), "DecidableEq": ("DecidableEq", "<"),
         "Fin": ("Fin", "(")}
VALUES = {"zero": "Zero", "suc": "Succ", "true": "true", "false": "false", "none": "None", "some": "Some",
          "inl": "Sum::inl", "inr": "Sum::inr", "[]": "Nil", "tt": "()",
          "min": "min", "max": "max", "id": "id"}
# (upstream module, name) -> Heather function with the same argument order.
FUNCTIONS = {("std.List", "map"): "List::map", ("std.List", "foldr"): "List::foldr",
             ("std.Option", "map"): "Option::map", ("std.Option", "get_or"): "Option::getD",
             ("X86.Std.BitVec", "toNat"): "BitVec::toNat", ("X86.Std.BitVec", "toInt"): "BitVec::toInt",
             ("X86.Std.BitVec", "neg"): "BitVec::neg", ("X86.Std.BitVec", "getLsbD"): "BitVec::getLsbD",
             ("X86.Std.BitVec", "setWidth"): "BitVec::setWidth", ("X86.Std.BitVec", "signExtend"): "BitVec::signExtend",
             ("X86.Std.BitVec", "sshiftRight"): "BitVec::sshiftRight", ("X86.Std.BitVec", "ofNat"): "BitVec::of_nat",
             ("X86.Std.BitVec", "ofInt"): "BitVec::of_int", ("X86.Std.BitVec", "allOnes"): "BitVec::allOnes",
             ("X86.Std.Nat", "ble"): "Nat::ble", ("X86.Std.Nat", "blt"): "Nat::blt",
             ("X86.Std.Int", "ble"): "Int::ble", ("X86.Std.Int", "blt"): "Int::blt",
             ("X86.Std.Int", "negOfNat"): "Int::neg_of_nat", ("X86.Std.Int", "natAbs"): "natAbs", ("X86.Std.Int", "toNat"): "toNat", ("X86.Std.Int", "neg"): "int_neg",
             ("std.List", "reverse"): "List::reverse", ("X86.Std.Nat", "log2"): "Nat::log2",
             ("X86.Std.Nat", "sqrt"): "Nat::sqrt", ("Prim.Native.Nat", "bit_xor"): "Nat::xor",
             ("X86.Std.Fin", "first"): "Fin::first", ("X86.Std.Fin", "succ"): "Fin::succ",
             ("X86.Std.Empty", "«elim»"): "Bottom::elim", ("X86.Std.Option", "bind"): "Option::bind"}
# Not translated from a module that is, since std has the same function.
IN_LIBRARY = {("X86.Std.Option", "bind"), ("X86.Std.List", "all"), ("X86.Std.List", "any"),
              ("X86.Std.List", "flatten"), ("X86.Std.List", "zip"),
              ("X86.Std.List", "take"), ("X86.Std.List", "drop"), ("X86.Std.List", "foldl"),
              ("X86.Std.List", "filter")}
# The comment on what we wrote ourselves.
OURS = "By hand."
# Left out: a proof that needs functions to be equal when their values are.
OMITTED = {("X86.Base.Table", "ext"),
           # This one needs Rattle's proofs about the interpreter.
           ("X86.Examples.StoreBuffering", "bothZero"),
           # For upstream's checks by evaluation, which are `Refl()` here.
           ("X86.Proofs.Encode.GetsField", "evident")}
# Propositions about numbers, and upstream's name for membership in a list.
RELATIONS = {"≤": "Le", "<": "Lt"}
NAMES = {"◌∈◌": "Member", "◌⧺◌": "joined", "◌⸬◌": "added"}
OPERATORS = {"+": "+", "-": "-", "*": "*", "/": "/", "%": "%", "&&": "&&", "||": "||",
             "&&&": "&", "|||": "|", "^^^": "⊕", "<<<": "<<", ">>>": ">>"}
# Types that upstream leaves to inference and Heather needs in place, by module,
# function and local name. Heather checks them like any other.
ANNOTATIONS = {("X86.Decode.GeneralField", "match", "toReg"): "DecodeM(CfcmovOperands(Size16Up::size(sz)))"}
CALLS = {"==": "beq", "!=": "bne", "<ᵇ": "blt", "≤ᵇ": "ble", "^": "pow", "#": "bv", "+++": "BitVec::append", "∷": "Cons",
         "++": "append"}
WORDS = {"import", "pub", "fn", "theorem", "axiom", "inductive", "coinductive", "mutual", "implicit", "inst", "mut",
         "let", "const", "var", "return", "for", "while", "if", "else", "match", "corec", "namespace", "by", "struct",
         "where", "Sort", "Nat", "Zero", "Succ"}


def ident(name):
    name = NAMES.get(name, name).strip("«»")
    name = name.replace("?", "_opt").replace("-", "_")
    if not re.match(r"[^\W\d][\w']*$|_$", name):
        raise Unsupported(f"name {name!r}")
    return name + "_" if name in WORDS else name


def onward(x):
    """`(a ++ b) ++ c` as `a ++ (b ++ c)`, which is the same list. Reading the
    first one takes every element of `a` through each `++` of the chain."""
    while x.kind == "infix" and x.op == "++" and x.left.kind == "infix" and x.left.op == "++":
        a, rest = x.left.left, Node("infix", x.line, op="++", left=x.left.right, right=x.right)
        x = Node("infix", x.line, op="++", left=a, right=rest)
    return x


class World:
    """Every declaration of the model, and what each name refers to."""

    def __init__(self, root):
        self.files = {}
        for sub in SUBTREES:
            base = os.path.join(root, sub)
            for folder, _, names in os.walk(base):
                for f in sorted(names):
                    if f.endswith(".antt"):
                        path = os.path.join(folder, f)
                        name = os.path.relpath(path, base)[:-5].replace("/", ".")
                        name = re.sub("^X86Example", "X86.Examples", name)
                        if not name.endswith(".Lib"):
                            self.files.setdefault(name, path)
        self.sources, self.types, self.shared = {}, None, None
        self.built = None

    def source(self, name):
        if name not in self.sources:
            with open(self.files[name], encoding="utf-8") as f:
                s = syntax.Source(name, f.read())
            s.by_name = {d.name: d for d in s.decls}
            s.constructors = {}
            for d in s.decls:
                d.module = name
                if d.kind == "data":
                    for names, type, _ in d.members:
                        for c in names:
                            s.constructors.setdefault(c, []).append(d)
            self.sources[name] = s
        return self.sources[name]

    def target(self, path, name, depth=0):
        """What `path.name` means: a declaration, a constructor, or something
        from outside the model."""
        if path in self.files:
            s = self.source(path)
            if name in s.by_name:
                return ("decl", s.by_name[name])
            for skipped in s.skipped:
                if skipped[1] == name:
                    raise Unsupported(f"{path}.{name}: {skipped}")
            wild = None
            for p, old, new in s.reexports:
                if old != "*" and new == name:
                    return self.target(p, old, depth + 1)
                if old == "*" and depth < 8:
                    p = p if p in self.files else f"{path}.{p}"
                    wild = wild or p in self.files and self.target(p, name, depth + 1)
            return wild or None
        module, _, type = path.rpartition(".")
        if module in self.files:
            found = self.target(module, type)
            if found and found[0] == "decl" and found[1].kind == "data" and \
                    any(name in m[0] for m in found[1].members):
                return ("ctor", found[1], name)
            return None
        return ("outside", path, name)

    def shared_type(self, name, module=""):
        """Whether several types of the model have this name."""
        if self.types is None:
            self.types = {}
            for m in self.files:
                for d in self.source(m).decls if not m.startswith("X86.Proofs") else ():
                    if d.kind != "def" or Emitter.is_type(d.type):
                        self.types[d.name] = self.types.get(d.name, 0) + 1
        return self.types.get(name, 0) > (not module.startswith("X86.Proofs")) or name in RELATIONS.values() or name in STANDARD_TYPES

    def twins(self, emitter):
        """The Heather paths that several modules declare, with the modules."""
        if self.shared is None:
            at = {}
            for m, decls in emitter.closure.need.items():
                for d in decls:
                    if m not in BY_HAND and not d.instance and not d.name.startswith("◌"):
                        space, name = emitter.path(d)
                        at.setdefault((space, name), set()).add(m)
                        # A type's constructors stand in its namespace too.
                        for names, _, _ in d.members if d.kind == "data" and space else ():
                            for c in names:
                                at.setdefault((space, emitter.constructor_name(d, c)), set()).add(m)
            self.shared = {p: ms for p, ms in at.items() if len(ms) > 1}
            self.everything = at
        return self.shared

    def constructors(self, emitter):
        """The Heather paths of all constructors, with the modules."""
        if self.built is None:
            self.built = {}
            for m, decls in emitter.closure.need.items():
                for d in decls:
                    if m not in BY_HAND and d.kind == "data":
                        for names, _, _ in d.members:
                            for c in names:
                                self.built.setdefault((ident(d.name), emitter.constructor_name(d, c)), set()).add(m)
        return self.built

    def functions(self, emitter):
        """The Heather paths of all declarations, with the modules."""
        self.twins(emitter)
        return self.everything

    def meanings(self, module, name):
        """All meanings of a name as written in `module`, with leftover fields."""
        s = self.source(module)
        out = []
        for path, old in s.scope.get(name, ()):
            out.append((self.target(path, old), []))
        if not out and name in s.by_name:
            out.append((("decl", s.by_name[name]), []))
        if not out and name.startswith("X86."):
            module = max((m for m in self.files if name.startswith(m + ".")), key=len, default=None)
            if module:
                return [(self.target(module, name[len(module) + 1:]), [])]
        if not out:
            out += [(("ctor", d, name), []) for d in s.constructors.get(name, ())]
        if not out and "." in name:
            first, *rest = name.split(".")
            if first in s.modules:
                found = self.target(s.modules[first], rest[0])
                if found and found[0] == "decl" and found[1].kind == "data" and rest[1:] and \
                        any(rest[1] in m[0] for m in found[1].members):
                    return [(("ctor", found[1], rest[1]), rest[2:])]
                if found:
                    return [(found, rest[1:])]
            for (found, _) in self.meanings(module, first):
                if found and found[0] == "decl" and found[1].kind == "data":
                    if any(rest[0] in m[0] for m in found[1].members):
                        out.append((("ctor", found[1], rest[0]), rest[1:]))
                elif found and found[0] == "decl" and found[1].kind == "def":
                    out.append((found, rest))
                elif found and found[0] == "outside" and found[2] in ("Option", "Bool"):
                    out.append((("outside", found[1], rest[0]), rest[1:]))
        for found, _ in out:
            if found is None:
                raise Unsupported(f"{module}: {name} leads nowhere")
        unique = []
        for x in out:
            if not any(x[1] == y[1] and x[0][0] == y[0][0] and all(a is b or a == b for a, b in zip(x[0], y[0])) for y in unique):
                unique.append(x)
        return unique

    def operator(self, module, name):
        found = self.meanings(module, name)
        if len(found) != 1:
            raise Unsupported(f"{module}: operator {name} has {len(found)} meanings")
        return found[0][0]


def mixfix(node):
    if node.kind == "infix" and node.op not in ("→", "×", "⊎") or node.kind == "section":
        return f"◌{node.op}◌"
    if node.kind == "prefix":
        return f"{node.op}◌"
    return None


def nodes(x):
    """Every expression in a declaration, with the names bound around it left out."""
    if isinstance(x, Node):
        yield x
        for k, v in x.__dict__.items():
            if k not in ("kind", "line", "paren"):
                yield from nodes(v)
    elif isinstance(x, (list, tuple)):
        for y in x:
            yield from nodes(y)
    elif isinstance(x, syntax.Binder):
        yield from nodes(x.type)
    elif isinstance(x, syntax.Decl):
        yield from nodes([x.type, x.section, x.clauses])
        if x.kind != "def":
            yield from nodes([x.params, [m[1] for m in x.members]])
    elif isinstance(x, syntax.Source):
        for d in x.decls:
            yield from nodes(d)


def is_discrete(d):
    type = d.type
    while type.kind == "pi":
        type = type.result
    return d.instance and type.kind == "app" and type.head.kind == "name" and type.head.text == "DecidableEq"


# Types of the standard library that upstream's own would clash with.
STANDARD_TYPES = {"Facts"}


class Closure:
    """The declarations that some roots need, in upstream's own order. The root
    `Module.*` is a whole file, and `all` the whole model: everything but the proofs about it
    and the example `Add`, which needs them and which we have our own of. Of the small
    libraries under it, `all` takes only what the model uses."""

    def __init__(self, world, roots):
        self.world, self.need, self.edges = world, {}, {}
        todo = []
        for r in roots:
            if r == "all":
                for m in sorted(world.files):
                    if m.startswith("X86.") and not m.startswith(("X86.Proofs", "X86.Std", "X86.Init", "X86.Examples.Add")):
                        todo += world.source(m).decls
                continue
            module, _, name = r.rpartition(".")
            if name == "*":
                todo += world.source(module).decls
                continue
            todo.append(world.source(module).by_name[name])
        while todo:
            d = todo.pop()
            if d.module in BY_HAND or id(d) in self.edges or (d.module, d.name) in OMITTED | IN_LIBRARY:
                continue
            self.edges[id(d)] = refs = self.references(d)
            self.need.setdefault(d.module, []).append(d)
            todo += refs
        for ds in self.need.values():
            ds.sort(key=lambda d: d.line)

    def references(self, d):
        w, s, out = self.world, self.world.source(d.module), []
        todo = list(nodes(d))
        opened = set()
        for x in todo:
            # A set of rules stands for the lemmas in it.
            if x.kind == "name" and x.text in s.rulesets and x.text not in opened:
                opened.add(x.text)
                todo += nodes(s.rulesets[x.text])
            names = [x.text] if x.kind == "name" else [mixfix(x)] if mixfix(x) else ["◌>>=◌"] if x.kind == "do" else []
            for name in names:
                if name.startswith("◌>>") and name not in s.scope and name not in s.by_name:
                    continue
                for found, _ in w.meanings(d.module, name):
                    if found[0] in ("decl", "ctor"):
                        # A bound variable can have the name of something later.
                        if found[1].module != d.module or found[1].line <= d.last:
                            out.append(found[1])
                if x.kind == "do" and "bind" in s.by_name:
                    out.append(s.by_name["bind"])
        # Instances are found by their type, so the ones in reach count.
        for name, targets in s.scope.items():
            for path, old in targets:
                found = w.target(path, old)
                if found and found[0] == "decl" and found[1].instance:
                    out.append(found[1])
        for other in s.decls:
            if other.instance and other is not d and other.line < d.last:
                out.append(other)
        return out


def enclosed(text):
    """Whether one pair of parentheses holds all of the text, unlike in `(a) | (b)`."""
    depth = 0
    for i, c in enumerate(text):
        depth += (c == "(") - (c == ")")
        if depth == 0:
            return c == ")" and i == len(text) - 1
    return False


class Emitter:
    """One file of Heather."""
    # Whether a file may come out without some of its declarations.
    partial = False

    def __init__(self, world, closure, module):
        self.world, self.module, self.source = world, module, world.source(module)
        self.closure, self.imports, self.space = closure, set(), None
        self.used_comments = set()
        self.local_wants = {}
        self.locals, self.lifted = {}, set()
        self.current, self.chosen = None, {}

    # --- names

    def fail(self, node, why):
        raise Unsupported(f"{self.module}:{getattr(node, 'line', node)}: {why}")

    def path(self, d):
        """The Heather path of a declaration."""
        if d.kind != "def":
            # Types whose names would clash go by the module's name as well.
            owner, dash, rest = d.name.partition("-")
            if dash:
                return ident(owner), ident(rest)
            owner = d.module.rpartition(".")[2]
            return ident(owner) if d.name != owner and self.world.shared_type(d.name, d.module) else None, ident(d.name)
        name = {"◌>>=◌": "bind"}.get(d.name, d.name)
        owner, dash, rest = name.partition("-")
        if dash and (owner[:1].isupper()):
            return ident(owner), ident(rest)
        if self.is_type(d.type):
            owner = d.module.rpartition(".")[2]
            return ident(owner) if d.name != owner and self.world.shared_type(d.name, d.module) else None, ident(name)
        return ident(d.module.rpartition(".")[2]), ident(name)

    @staticmethod
    def is_type(t):
        while t.kind == "pi" or t.kind == "infix" and t.op == "→":
            t = t.result if t.kind == "pi" else t.right
        return t.kind == "app" and t.head.kind == "name" and t.head.text == "Type"

    def reach(self, d):
        if d.module != self.module and d.module not in BY_HAND:
            self.imports.add("x86::" + "::".join(d.module.split(".")[1:]))

    def reference(self, d, env, node):
        if d.module in BY_HAND or (d.module, d.name) in IN_LIBRARY:
            return self.outside(d.module, d.name, node)
        self.reach(d)
        space, name = self.path(d)
        if d.module != self.module and d.module in self.world.twins(self).get((space, name), ()):
            # Say which of the two this file means, once at its top.
            path = f"{space}::{name}" if space else name
            home = "x86::" + "::".join(d.module.split(".")[1:])
            chosen = self.chosen.setdefault(path, home)
            if chosen != home or self.module in self.world.twins(self)[space, name]:
                return f"{home}::{path}"
            return path
        if space is None:
            return name
        if space == self.space and d.module == self.module and name not in env.values():
            return name
        return f"{space}::{name}"

    def outside(self, path, name, node):
        self.imports.add(BASIC)
        if path == "X86.Std.BitVec" or name in ("BitVec",):
            self.imports.add(BITS)
        elif path in ("X86.Std.Fin", "X86.Std.Nat", "X86.Std.Int") or name == "Fin":
            self.imports.add("x86::Std::Fin" if name == "Fin" else "x86::" + path[4:].replace(".", "::"))
        elif path == "Prim.Native.Nat":
            self.imports.add("x86::Std::Nat")
        if (path, name) in FUNCTIONS:
            return FUNCTIONS[path, name]
        if name in TYPES:
            return TYPES[name][0]
        if name in VALUES:
            return VALUES[name]
        self.fail(node, f"{path}.{name} has no counterpart")

    def meanings(self, name, node):
        return self.world.meanings(getattr(node, "module", None) or self.module, name)

    def constructor(self, name, node):
        """The constructors a name can stand for, or None for anything else."""
        try:
            found = self.meanings(name, node)
        except Unsupported:
            return None
        out = []
        for f, rest in found:
            if rest:
                return None
            if f[0] == "ctor":
                self.reach(f[1])
                out.append((f[1], f[2]))
            elif f[0] == "outside" and f[2] in VALUES and f[2] not in ("min", "max"):
                out.append((None, VALUES[f[2]].split("::")[-1]))
            else:
                return None
        return out or None

    # --- expressions

    def atom(self, x, env):
        """Text that can stand beside an operator or before a dot."""
        text = self.expr(x, env)
        loose = x.kind in ("lambda", "if", "pi", "let", "prefix", "do") or x.kind == "infix" and x.op not in CALLS and x.op not in ("×", "⊎") \
            or x.kind == "record" and x.base is not None or x.kind == "elim"
        return f"({text})" if loose and not enclosed(text) else text

    def expr(self, x, env, want=None):
        form = getattr(self, "e_" + x.kind, None)
        if form is None:
            self.fail(x, f"{x.kind} outside a proof")
        return form(x, env, want)

    def e_number(self, x, env, want):
        return x.text

    def e_name(self, x, env, want):
        return self.apply_name(x, [], env, want)

    def e_app(self, x, env, want):
        if x.head.kind == "name":
            return self.apply_name(x.head, x.args, env, want)
        return f"{self.atom(x.head, env)}({', '.join(self.args(x.args, env))})"

    def args(self, args, env):
        for mode, name, _ in args:
            if mode != "explicit":
                raise Unsupported(f"{self.module}: implicit argument of an unknown function")
        return [self.expr(a, env) for _, _, a in args]

    def apply_name(self, head, args, env, want):
        name = head.text
        if name == "Type":
            if len(args) != 1 or args[0][2].kind != "number":
                self.fail(head, "a type without a level")
            return "Sort" if args[0][2].text == "0" else f"Sort({args[0][2].text})"
        if name == "_" and not args:
            return "_"
        if name == "Unit":
            return "Unit"
        if name == "⊥":
            self.imports.add(BASIC)
            return "Bottom"
        if name == "tt":
            return "()"
        if name in self.locals:
            text, outer = self.locals[name]
            args = [("explicit", None, Node("name", head.line, text=n)) for n in outer] + args
            return self.call(text, args, env)
        # A local variable, with fields after dots.
        first, *fields = name.split(".")
        if fields and first in self.locals and first not in env:
            text, outer = self.locals[first]
            whole = self.call(text, [("explicit", None, Node("name", head.line, text=n)) for n in outer], env)
            return self.call(whole + self.fields_text(first, fields), args, env)
        if first in env:
            wants = self.local_wants.get(first, ()) if not fields else ()
            return self.call(env[first] + self.fields_text(first, fields), args, env, wants=wants)
        if len(name) > 2 and name[0] == name[-1] == "◌" and not args and name[1:-1] in syntax.INFIX:
            a, b = self.name_apart("a", env), self.name_apart("b", env)
            node = Node("infix", head.line, op=name[1:-1], left=Node("name", head.line, text=a), right=Node("name", head.line, text=b))
            return f"|{a}, {b}| {self.expr(node, {**env, a: a, b: b})}"
        found = self.meanings(name, head)
        if not found and len(fields) == 1:
            return self.projection(first, fields[0], args, env, head)
        if not found:
            self.fail(head, f"unknown name {name}")
        if len(found) > 1 and want is not None:
            chosen = [x for x in found if x[0][0] == "ctor" and x[0][1] is want and not x[1]]
            found = chosen or found
        if len(found) > 1 and all(f[0] == "ctor" and not rest for f, rest in found):
            # A constructor of a type with fewer fields can't be meant.
            size = lambda f: len(self.wants(f[1], f[2]))
            fits = [x for x in found if size(x[0]) == len(args)] or [x for x in found if size(x[0]) > len(args)]
            found = fits or found
        if len(found) > 1:
            if all(f[0] == "ctor" and not rest for f, rest in found):
                # The expected type picks the one that is meant.
                for f, _ in found:
                    self.reach(f[1])
                names = {self.constructor_name(f[1], f[2]) for f, _ in found}
                holes = {tuple(self.constructor_holes(f[1], f[2])) for f, _ in found}
                if len(names) == 1 and len(holes) == 1:
                    return self.call(names.pop(), args, env, holes.pop(), wants=self.wants(found[0][0][1], found[0][0][2]))
            self.fail(head, f"{name} has {len(found)} meanings")
        meaning, rest = found[0]
        fields = "".join("." + self.field(f) for f in rest) if meaning[0] != "decl" else "".join("." + f for f in rest)
        if meaning[0] == "ctor" and meaning[1].module in BY_HAND:
            self.imports.add("x86::" + meaning[1].module[4:].replace(".", "::"))
            return self.call(self.constructor_name(meaning[1], meaning[2]), args, env)
        if meaning[0] == "ctor":
            d, c = meaning[1], meaning[2]
            self.reach(d)
            return self.call(f"{self.constructor_owner(d, c, env, head)}::{self.constructor_name(d, c)}{fields}", args, env, self.constructor_holes(d, c), wants=self.wants(d, c))
        if meaning[0] == "outside" or meaning[1].module in BY_HAND:
            path, plain = (meaning[1], meaning[2]) if meaning[0] == "outside" else (meaning[1].module, meaning[1].name)
            text = self.outside(path, plain, head)
            if text == "id" and not args:
                # A constructor of the model has this name too.
                return "|x| x"
            if plain in TYPES and TYPES[plain][1]:
                return self.type_call(text, [TYPES[plain][1]] * len(args), args, env)
            if (path, plain) == ("X86.Std.BitVec", "ofNat") and len(args) == 2:
                return f"bv({self.expr(args[1][2], env)}, {self.expr(args[0][2], env)})"
            if (path, plain) in {("std.Option", "map"), ("X86.Std.List", "take"), ("X86.Std.List", "drop"), ("X86.Std.List", "filter")} and len(args) == 2:
                return self.call(text, [args[1], args[0]], env, wants=[want])
            if (path, plain) in {("std.List", "foldr"), ("X86.Std.List", "foldl")} and len(args) == 3:
                return self.call(text, [args[2], args[0], args[1]], env, wants=[want])
            return self.call(text, args, env, wants=[want])
        d = meaning[1]
        text = self.reference(d, env, head) + self.fields_text(name[:len(name) - len(".".join(rest)) - 1] if rest else name, rest)
        around = self.section_arguments(d, head, env)
        if rest and around and d.kind == "def":
            text = self.call(self.reference(d, env, head), around, env) + text[len(self.reference(d, env, head)):]
            return self.call(text, args, env)
        args = around + args
        if d.kind != "def":
            if fields:
                self.fail(head, "a field of a type")
            given = [self.head_type(b.type, d.module) for b in d.section + d.params if b.mode == "explicit" for _ in b.names]
            wants = given + self.explicit(d.type, lambda t: self.head_type(t, d.module))
            return self.type_call(text, self.parameter_kinds(d), args, env, d is self.current, wants)
        return self.call(text, args, env, implicits=self.implicits(d), wants=self.told(d, args, self.wants(d, None, want)))

    def told(self, d, args, wants):
        """`wants`, with what a field's type says about the others: in
        `Table.get r.mask k`, the type of `mask` tells the one of `k`."""
        types, known, given = self.explicit(d.type, lambda t: t), {}, [a for m, _, a in args if m == "explicit"]
        for t, a in zip(types, given):
            if t.kind != "app" or a.kind != "name" or "." not in a.text:
                continue
            field, last = a.text.rpartition(".")[2], lambda x: x.head.text.rpartition(".")[2] if x.kind == "app" and x.head.kind == "name" else None
            full = [(u, r.module) for ds in self.closure.need.values() for r in ds if r.kind == "record"
                    for names, u, _ in r.members if field in names and last(u) and last(u) == last(t)]
            for u, module in full:
                for (_, _, v), (_, _, x) in zip(t.args, u.args):
                    if v.kind == "name":
                        type = self.head_type(x, module)
                        known.setdefault(v.text, {})[id(type)] = type
        def one(t, w, a):
            found = [k for k in known.get(t.text, {}).values() if k] if t.kind == "name" else []
            if a.kind == "record" and a.base is None:
                names = {n for n, _, _ in a.fields}
                found = [k for k in found if k.kind == "record" and set(self.fields_of(k)) == names]
            return w or (found[0] if len(found) == 1 else None)
        return [one(*x) for x in zip(types, wants, given)]

    def projection(self, owner, field, args, env, node):
        """`Record.field`, a field used as a function."""
        found = self.meanings(owner, node)
        if len(found) != 1 or found[0][0][0] != "decl" or found[0][0][1].kind != "record" or field not in self.fields_of(found[0][0][1]):
            self.fail(node, f"unknown name {owner}.{field}")
        if args:
            text = f"{self.atom(args[0][2], env)}.{self.field(field)}"
            return self.call(text, args[1:], env)
        x = self.name_apart("x", env)
        self.reach(found[0][0][1])
        return f"|{x}: {self.reference(found[0][0][1], env, node)}| {x}.{self.field(field)}"

    def section_arguments(self, d, node, env):
        """What a neighbour in the same section takes without saying so."""
        shared = {id(b) for b in self.current.section}
        return [("explicit", None, Node("name", node.line, text=f"(own) {n}" if f"(own) {n}" in env else n))
                for b in d.section if id(b) in shared and b.mode == "explicit" for n in b.names]

    def wants(self, d, constructor=None, want=None):
        """The type that each explicit argument should have, if it is one of
        the model's. An argument of the result's own type should be `want`."""
        if want is not None:
            result = d.type
            while result.kind == "pi" or result.kind == "infix" and result.op == "→":
                result = result.result if result.kind == "pi" else result.right
            result = self.innermost(result)
            if result.kind != "name" or result.text not in self.implicits(d):
                want = None
        def one(type):
            inner = self.innermost(type)
            if want is not None and inner.kind == "name" and inner.text == result.text:
                return want
            return self.head_type(type, d.module)
        return self.explicit(d.type if constructor is None else next(t for names, t, _ in d.members if constructor in names), one)

    @staticmethod
    def explicit(t, one):
        """`one` of the type of every explicit argument."""
        out = []
        while t.kind == "pi" or t.kind == "infix" and t.op == "→":
            if t.kind == "pi":
                out += [one(b.type) for b in t.binders if b.mode == "explicit" for _ in b.names]
                t = t.result
            else:
                out.append(one(t.left))
                t = t.right
        return out

    @staticmethod
    def innermost(type):
        """`α` in `DecodeM α` and `List α`."""
        while type.kind == "app" and type.args[-1][0] == "explicit":
            type = type.args[-1][2]
        return type

    def call(self, text, args, env, holes=(), implicits=None, wants=()):
        out, k, wants = [], 0, iter(wants)
        for mode, name, a in args:
            if mode == "explicit":
                out.append(self.expr(a, env, next(wants, None)))
                continue
            if implicits is None and name is None:
                raise Unsupported(f"{self.module}: implicit argument of {text}")
            if name is None:
                name, k = implicits[k], k + 1
            out.append(f"{ident(name)} = {self.expr(a, env)}")
        # A constructor whose arguments are all left out still takes them.
        bare = not out and holes and not any(True for _ in wants)
        out = self.fill(holes, (), out) if out else ["_"] * len(holes) if bare else out
        return f"{text}({', '.join(out)})" if out else text

    def type_call(self, text, kinds, args, env, own=False, wants=()):
        """`own` says that this is the type being declared, whose generic
        parameters go without saying."""
        given, types, values, wants = iter(args), [], [], iter(wants)
        for k in kinds:
            if k in ("{<", "{("):
                if not own and args:
                    (types if k == "{<" else values).append("_")
                elif k == "{(":
                    values.append("_")
                continue
            x = next(given, None)
            if x is None:
                break
            if x[0] != "explicit":
                raise Unsupported(f"{self.module}: arguments of {text}")
            (types if k == "<" else values).append(self.expr(x[2], env, next(wants, None)))
        if next(given, None) is not None:
            raise Unsupported(f"{self.module}: arguments of {text}")
        return text + (f"<{', '.join(types)}>" if types else "") + (f"({', '.join(values)})" if values else "")

    def parameter_kinds(self, d):
        out = []
        for b in d.section + d.params:
            if b.mode != "instance":
                kind = "<" if self.is_type(b.type) and b.type.kind == "app" else "("
                out += [kind if b.mode == "explicit" else "{" + kind] * len(b.names)
        t = d.type
        while t.kind in ("infix", "pi"):
            out += ["("] * (sum(len(b.names) for b in t.binders) if t.kind == "pi" else 1)
            t = t.result if t.kind == "pi" else t.right
        return out

    def implicits(self, d):
        out = [n for b in d.section if b.mode == "implicit" for n in b.names]
        t = d.type
        while t.kind == "pi":
            out += [n for b in t.binders if b.mode == "implicit" for n in b.names]
            t = t.result
        return out

    def constructor_owner(self, d, c, env, node):
        return self.reference(d, env, node)

    def constructor_name(self, d, c):
        return {"ofNat": "OfNat", "negSucc": "NegSucc"}[c] if d.module == "X86.Std.Int" else ident(c)

    def constructor_holes(self, d, c):
        """Heather's constructors take every argument in the open, so `_` stands
        for the ones that upstream leaves out. Gives their positions."""
        type, out, k = next(t for names, t, _ in d.members if c in names), [], 0
        while type.kind == "pi" or type.kind == "infix" and type.op == "→":
            for b in type.binders if type.kind == "pi" else [None]:
                for _ in b.names if b else [None]:
                    if b and b.mode == "implicit":
                        out.append(k)
                    k += 1
            type = type.result if type.kind == "pi" else type.right
        return out

    @staticmethod
    def fill(holes, given, explicit):
        """All arguments in order, with `given` or `_` at the hidden positions."""
        given, explicit, out = iter(given), iter(explicit), []
        for k in range(1000):
            x = next(given, "_") if k in holes else next(explicit, None)
            if x is None:
                break
            out.append(x)
        return out

    def field(self, name):
        return {"0": "fst", "1": "snd", "2": "snd.snd"}.get(name) or ident(name)

    def component(self, first, field):
        """A field of a variable. `y.1` is the middle of a triple, and only
        the uses of `y.2` tell a triple from a pair."""
        return "snd.fst" if field == "1" and first in self.triples else self.field(field)

    def fields_text(self, first, fields):
        return "".join("." + self.component(first, f) for f in fields)

    def find_triples(self, body):
        self.triples = {x.text.split(".")[0] for x in nodes(body) if x.kind == "name" and re.match(r"[^.]+\.2(\.|$)", x.text)}

    def e_project(self, x, env, want):
        return f"{self.atom(x.value, env)}.{self.field(x.field)}"

    def e_infix(self, x, env, want):
        if x.op in ("×", "⊎"):
            self.imports.add(BASIC)
            return f"{'Pair' if x.op == '×' else 'Sum'}<{self.expr(x.left, env)}, {self.expr(x.right, env)}>"
        if x.op == "→":
            left = self.expr(x.left, env)
            whole = x.left.kind == "pi" or x.left.kind == "infix" and x.left.op == "→"
            return f"{f'({left})' if whole else left} → {self.expr(x.right, env)}"
        if x.op == "↔":
            return f"{self.atom(x.left, env)} ↔ {self.atom(x.right, env)}"
        if x.op == "≢":
            return f"¬({self.atom(x.left, env)} == {self.atom(x.right, env)})"
        if x.op == "≡":
            return f"{self.atom(x.left, env)} == {self.atom(x.right, env)}"
        if x.op in RELATIONS:
            self.imports.add("x86::Std::Nat")
            return f"{RELATIONS[x.op]}({self.expr(x.left, env)}, {self.expr(x.right, env)})"
        if x.op == "∈":
            name = Node("name", x.line, text="◌∈◌")
            return self.apply_name(name, [("explicit", None, x.left), ("explicit", None, x.right)], env, None)
        self.standard(x)
        if x.op in CALLS:
            a, b = self.expr(x.left, env), self.expr(x.right, env)
            if x.op == "∷" and b == "Nil":
                return f"[{a}]"
            return f"{CALLS[x.op]}({a}, {b})"
        if x.op not in OPERATORS:
            self.fail(x, f"operator {x.op}")
        a, b = self.atom(x.left, env), self.atom(x.right, env)
        # A chain of one operator keeps its natural shape.
        if x.left.kind == "infix" and x.left.op == x.op and syntax.INFIX[x.op][1] == "l" and not x.left.paren:
            a = self.expr(x.left, env)
        if x.right.kind == "infix" and x.right.op == x.op and syntax.INFIX[x.op][1] == "r" and not x.right.paren:
            b = self.expr(x.right, env)
            return f"{a} {OPERATORS[x.op]} {b}" if x.op in ("&&", "||") else f"{a} {OPERATORS[x.op]} ({b})"
        return f"{a} {OPERATORS[x.op]} {b}"

    def e_pi(self, x, env, want):
        env = dict(env)
        types, values = self.generics(x.binders, env)
        if types:
            self.fail(x, "a function type over types")
        return f"({', '.join(values)}) → {self.expr(x.result, env)}"

    def e_sigma(self, x, env, want):
        """`(x : A) × B`, a pair whose second part may depend on the first."""
        env, names = dict(env), []
        for b in x.binders:
            type = self.expr(b.type, env)
            names += [(self.bind(n, env), type) for n in b.names]
        out = self.expr(x.result, env)
        for n, type in reversed(names):
            out = f"Sigma(|{n}: {type}| {out})" if type != "_" else f"Sigma(|{n}| {out})"
        return out

    def standard(self, x):
        """An operator must be the one from the hand-written base."""
        found = self.world.operator(self.module, mixfix(x))
        if found[0] == "decl" and found[1].module not in BY_HAND:
            self.fail(x, f"{x.op} is redefined")
        self.imports.add(BASIC)
        if x.op in ("&&&", "|||", "^^^", "<<<", ">>>", "+++", "#", "~~~"):
            self.imports.add(BITS)
        elif x.op in ("<ᵇ", "≤ᵇ"):
            self.imports.add("x86::Base::Prelude")

    def e_prefix(self, x, env, want):
        if x.op == "¬":
            return f"¬{self.atom(x.arg, env)}"
        self.standard(x)
        if x.op == "~~~":
            return f"BitVec::complement({self.expr(x.arg, env)})"
        return f"!{self.atom(x.arg, env)}"

    def e_section(self, x, env, want):
        v = self.name_apart("x", env)
        env = {**env, "◌": v}
        hole = Node("name", x.line, text="◌")
        body = Node("infix", x.line, op=x.op, left=x.left or hole, right=x.right or hole)
        return f"|{v}| {self.expr(body, env)}"

    def e_action(self, x, env, want):
        return f"(<- {self.expr(x.value, env)})"

    def e_tuple(self, x, env, want):
        self.imports.add(BASIC)
        items = [self.expr(i, env) for i in x.items]
        out = items[-1]
        for i in reversed(items[:-1]):
            out = f"({i}, {out})"
        return out

    def e_list(self, x, env, want):
        """The elements have the type that `want` looks for inside a list."""
        if not x.items:
            self.imports.add(BASIC)
            return "Nil"
        parts = [self.commented(i.line, self.expr(i, env, want)) for i in x.items]
        if len(x.items) > 3 and x.items[-1].line != x.line:
            return "[\n" + ",\n".join(parts) + "\n]"
        return "[" + ", ".join(parts) + "]"

    def e_if(self, x, env, want):
        self.no_action(x.yes, x.no)
        return f"if {self.expr(x.cond, env)} {self.braced(x.yes, env, want)} else {self.expr(x.no, env, want) if x.no.kind == 'if' else self.braced(x.no, env, want)}"

    def braced(self, x, env, want=None):
        """The body of a function or branch. Actions inside run there."""
        text = self.expr(x, env, want)
        return text if x.kind in ("do", "let") and text.startswith("{") else "{ " + text + " }"

    def no_action(self, *xs):
        """Upstream runs an action before the whole statement, even one inside
        a branch. Heather runs it in the branch. Refuse to guess."""
        for x in xs:
            for y in self.shallow(x):
                if y.kind == "action":
                    self.fail(y, "an action inside a branch or a function")

    def shallow(self, x):
        if isinstance(x, Node):
            yield x
            if x.kind != "do":
                for k, v in x.__dict__.items():
                    if k not in ("kind", "line", "paren"):
                        yield from self.shallow(v)
        elif isinstance(x, (list, tuple)):
            for y in x:
                yield from self.shallow(y)

    def e_lambda(self, x, env, want):
        self.no_action(x.body)
        env, out = dict(env), []
        for names, type in x.binders:
            shown = f": {self.expr(type, env)}" if type else ""
            for n in names:
                out.append((self.bind(n, env) if n != "_" else "_") + shown)
        return f"|{', '.join(out)}| {self.expr(x.body, env, want)}"

    def e_let(self, x, env, want):
        self.no_action(x.body)
        env = dict(env)
        line = self.set_line(x, env)
        return "{ " + line + " " + self.expr(x.body, env, want) + " }"

    def set_line(self, x, env):
        type = f": {self.expr(x.type, env)}" if x.type else ""
        if not isinstance(x.name, Node) and (self.module, self.function_name, x.name) in ANNOTATIONS:
            type = ": " + ANNOTATIONS[self.module, self.function_name, x.name]
        value = self.expr(x.value, env, self.head_type(x.type, self.module) if x.type else None) if type else self.inferred(x.value, env)
        if isinstance(x.name, Node):
            v = self.name_apart("pair", env)
            env["(pair)"] = v
            self.parts(x.name, v, env)
            return f"let {v}{type} = {value};"
        return f"let {self.bind(x.name, env)}{type} = {value};"

    def inferred(self, x, env):
        """An expression where nothing else says what its type is."""
        return self.expr(x, env)

    def e_do(self, x, env, want):
        env, lines = dict(env), []
        for s in x.body[:-1]:
            if s.kind == "set":
                line = self.set_line(s, env)
            elif s.kind == "run":
                line = f"<- {self.expr(s.value, env)};"
            else:
                value = self.expr(s.value, env)
                if s.pattern.kind == "tuple":
                    v = self.name_apart("pair", env)
                    env["(pair)"] = v
                    self.parts(s.pattern, v, env)
                    line = f"let {v} <- {value};"
                elif s.pattern.kind == "name":
                    type = f": {self.expr(s.type, env)}" if s.type else ""
                    line = f"let {self.bind(s.pattern.text, env)}{type} <- {value};"
                else:
                    self.fail(s, "pattern")
            lines.append(self.commented(s.line, line))
        last = x.body[-1]
        if last.kind != "run":
            self.fail(last, "a block without a result")
        text = self.commented(last.line, self.expr(last.value, env, want))
        trailing = self.trailing(x.line)
        if not lines and not trailing and not any(y.kind == "action" for y in self.shallow(last.value)):
            return text
        if trailing:
            return "{ // " + trailing + "\n" + "\n".join(lines + [text]) + "\n}"
        return "{\n" + "\n".join(lines + [text]) + "\n}" if lines else "{ " + text + " }"

    def parts(self, pattern, text, env):
        """Name the parts of a tuple by where they stand in it."""
        for i, p in enumerate(pattern.items):
            at = text + ".snd" * i + (".fst" if i < len(pattern.items) - 1 else "")
            if p.kind == "tuple":
                self.parts(p, at, env)
            elif p.kind == "name":
                env[p.text] = at
            else:
                self.fail(p, "tuple pattern")

    def e_elim(self, x, env, want):
        self.no_action([a[1] for a in x.arms])
        rows = []
        for pattern, body, line in x.arms:
            inner = dict(env)
            shown = self.arm(x.value, pattern, inner)
            rows.append(self.commented(line, f"{shown} => {self.expr(body, inner, want)}"))
        return f"match {self.inferred(x.value, env)} {{\n" + ",\n".join(rows) + "\n}"

    def arm(self, value, pattern, env):
        """The pattern of an arm of a match on `value`."""
        return self.pattern(pattern, env)

    # --- records

    def fields_of(self, d):
        return [n for names, _, _ in d.members for n in names]

    def e_record(self, x, env, want):
        if x.base is not None:
            groups = {}
            for name, value, line in x.fields:
                head, _, rest = name.partition(".")
                groups.setdefault(head, []).append((rest, value, line))
            base = self.atom(x.base, env)
            out = []
            for name, parts in groups.items():
                if parts[0][0]:
                    inner = Node("record", x.line, fields=parts, base=Node("project", x.line, value=x.base, field=name))
                    value = self.expr(inner, env)
                else:
                    value = self.expr(parts[0][1], env, self.shared_field(name))
                out.append(f"{ident(name)} = {value}")
            return f"{base} with {{ {', '.join(out)} }}"
        d = self.record_type(x, want)
        self.reach(d)
        parts = [self.commented(line, f"{ident(n)} = {self.expr(v, env, self.field_type(d, n))}") for n, v, line in x.fields]
        # Heather wants fields that a record inherits under the parent's name.
        many = len(parts) > 3
        return f"{self.reference(d, env, x)}(" + (("\n" + ",\n".join(parts) + "\n") if many else ", ".join(parts)) + ")"

    def shared_field(self, name):
        """The type of a field that means the same in every record in use, or None."""
        found = [t for ds in self.closure.need.values() for d in ds if d.kind == "record" and name in self.fields_of(d)
                 if (t := self.field_type(d, name)) is not None]
        return found[0] if found and all(x is found[0] for x in found) else None

    def field_type(self, d, name):
        type = next(t for names, t, _ in d.members if name in names)
        return self.head_type(type, d.module)

    def head_type(self, type, module):
        """The type of the model that a type is, looking inside lists and actions, or None."""
        while type.kind == "app" and type.head.kind == "name" and type.head.text in ("List", "Option"):
            type = type.args[0][2]
        head = type.head if type.kind == "app" else type
        if head.kind != "name":
            return None
        try:
            found = self.world.meanings(module, head.text)
        except Unsupported:
            return None
        if len(found) == 1 and found[0][0][0] == "decl":
            d = found[0][0][1]
            if d.kind != "def":
                return d
            if d.kind == "def" and type.kind == "app" and any(self.is_type(b.type) for b in getattr(d.type, "binders", ())):
                return self.head_type(type.args[-1][2], module)
            if d.kind == "def" and self.is_type(d.type) and d.clauses:
                body = d.clauses[0][1]
                return self.result_type(body, d.module)
        return None

    def result_type(self, t, module):
        while t.kind == "pi" or t.kind == "infix" and t.op == "→":
            t = t.result if t.kind == "pi" else t.right
        return self.head_type(t, module)

    def record_type(self, x, want):
        names = {n for n, _, _ in x.fields}
        if want is not None and want.kind == "record" and set(self.fields_of(want)) == names:
            return want
        found = {}
        s = self.source
        for d in s.decls:
            if d.kind == "record" and set(self.fields_of(d)) == names:
                found[id(d)] = d
        for targets in s.scope.values():
            for path, old in targets:
                t = self.world.target(path, old)
                if t and t[0] == "decl" and t[1].kind == "record" and set(self.fields_of(t[1])) == names:
                    found[id(t[1])] = t[1]
        if not found:
            for ds in self.closure.need.values():
                for d in ds:
                    if d.kind == "record" and set(self.fields_of(d)) == names:
                        found[id(d)] = d
        if len(found) != 1:
            self.fail(x, f"{len(found)} records have the fields {sorted(names)}")
        return next(iter(found.values()))

    # --- patterns and binders

    def name_apart(self, name, env):
        """A name that hides nothing still in use."""
        name = ident(name)
        # A name can stand for a part, such as `pair.snd.fst`.
        used = {t for v in env.values() for t in re.findall(r"[\w']+", v)}
        while name in used:
            name += "'"
        return name

    def bind(self, name, env):
        # A neighbour's call still means the section's variable of this name.
        if name in env and self.current and any(name in b.names for b in self.current.section):
            env.setdefault(f"(own) {name}", env[name])
        env[name] = name if name == "_" else ident(name)
        taken = [k for k, v in env.items() if v == env[name] and k != name]
        if taken:
            env[name] = self.name_apart(env[name], {k: v for k, v in env.items() if k != name})
        return env[name]

    def built(self, x, name, type):
        """The constructors that a pattern can start with. Its type decides
        between constructors of one name."""
        c = self.constructor(name, x)
        if c and len(c) > 1 and type:
            c = [(d, n) for d, n in c if d is type] or c
        return c

    def pattern(self, x, env, type=None):
        if x.kind == "name":
            if x.text == "_":
                return "_"
            c = self.built(x, x.text, type)
            if c is None:
                return self.bind(x.text, env)
            names = {self.constructor_name(d, n) if d else n for d, n in c}
            if len(names) != 1:
                self.fail(x, "pattern")
            hidden = {len(self.constructor_holes(d, n)) if d else 0 for d, n in c}
            return names.pop() + (f"({', '.join('_' * max(hidden))})" if max(hidden) else "")
        if x.kind == "number":
            return x.text
        if x.kind == "list":
            out = "Nil"
            for i in reversed([self.pattern(i, env) for i in x.items]):
                out = f"Cons({i}, {out})"
            return out
        if x.kind == "tuple":
            parts = [self.pattern(i, env) for i in x.items]
            out = parts[-1]
            for p in reversed(parts[:-1]):
                out = f"({p}, {out})"
            return out
        if x.kind == "infix" and x.op == "∷":
            return f"Cons({self.pattern(x.left, env)}, {self.pattern(x.right, env)})"
        if x.kind == "app" and x.head.kind == "name":
            c = self.built(x, x.head.text, type)
            if not c:
                self.fail(x, f"pattern head {x.head.text}")
            holes = {tuple(self.constructor_holes(d, n)) if d else () for d, n in c}
            names = {self.constructor_name(d, n) if d else n for d, n in c}
            if len(names) != 1 or len(holes) != 1:
                self.fail(x, "pattern")
            given = [self.pattern(a, env) for m, _, a in x.args if m == "implicit"]
            shown = [self.pattern(a, env) for m, _, a in x.args if m == "explicit"]
            return f"{names.pop()}({', '.join(self.fill(holes.pop(), given, shown))})"
        self.fail(x, f"pattern {x.kind}")

    # --- comments

    def trailing(self, line):
        c = self.source.comments.get(line)
        if c and not c[1] and line not in self.used_comments:
            self.used_comments.add(line)
            return c[0]
        return None

    def commented(self, line, text):
        """Put the comments that stand above `line` above `text`."""
        out = []
        k = line - 1
        while (c := self.source.comments.get(k)) and c[1] and k not in self.used_comments:
            self.used_comments.add(k)
            out.append(c[0])
            k -= 1
        return "".join(f"\n// {c}".rstrip() for c in reversed(out)) + ("\n" if out else "") + text

    # --- declarations

    def generics(self, binders, env):
        """`<A>` and `({ n: Nat }, x: T)` for the binders."""
        types, values = [], []
        for b in binders:
            star = b.type.kind == "app" and self.is_type(b.type)
            if star and b.mode == "implicit":
                types += [self.bind(n, env) for n in b.names]
                continue
            type = self.expr(b.type, env)
            names = [self.bind(n, env) for n in b.names]
            if b.mode == "instance":
                values += [f"inst {n}: {type}" for n in names]
            elif b.mode == "implicit":
                values.append(f"{{ {', '.join(names)}: {type} }}")
            else:
                values.append(f"{', '.join(names)}: {type}")
        return types, values

    def data(self, d):
        env, types, values = {}, [], []
        for b in d.section + d.params:
            if self.is_type(b.type) and b.type.kind == "app":
                types += [self.bind(n, env) for n in b.names]
            else:
                type = self.expr(b.type, env)
                inst = "inst " if b.mode == "instance" else ""
                values.append(f"{inst}{', '.join(self.bind(n, env) for n in b.names)}: {type}")
        head = self.path(d)[1] + (f"<{', '.join(types)}>" if types else "") + (f"({', '.join(values)})" if values else "")
        if d.kind == "record":
            return self.record(d, head, env)
        if d.type.kind != "app":
            head += f": {self.expr(d.type, env)}"
        rows = []
        for names, type, line in d.members:
            for n in names:
                rows.append(self.commented(line, ident(n) + self.constructor_type(d, type, dict(env))))
        return f"inductive {head} {{\n" + ",\n".join(rows) + "\n}"

    def constructor_type(self, d, type, env):
        parts, k = [], 0
        while True:
            if type.kind == "pi":
                for b in type.binders:
                    if b.mode == "instance":
                        self.fail(d.line, "an instance in a constructor")
                    t = self.expr(b.type, env)
                    parts.append(f"{', '.join(self.bind(n, env) for n in b.names)}: {t}")
                type = type.result
            elif type.kind == "infix" and type.op == "→":
                t = self.expr(type.left, env)
                name = self.name_apart("xyzuvw"[k], env)
                k += 1
                env[f"(field {k})"] = name
                parts.append(f"{name}: {t}")
                type = type.right
            else:
                break
        result = f": {self.expr(type, env)}" if d.type.kind != "app" else ""
        return (f"({', '.join(parts)})" if parts else "") + result

    def record(self, d, head, env):
        parents, rows = [], []
        for names, type, line in d.members:
            if len(names) == 1 and names[0] in d.opened:
                if rows:
                    self.fail(line, "an opened field after an ordinary one")
                parents.append(f"{self.expr(type, env)} as {ident(names[0])}")
                continue
            t = self.expr(type, env)
            for n in names:
                rows.append(self.commented(line, f"{self.bind(n, env)}: {t}"))
        extends = f" extends {', '.join(parents)}" if parents else ""
        return f"record {head}{extends} {{\n" + ",\n".join(rows) + "\n}"

    def unfolded(self, t):
        """A type written with an abbreviation, as what the abbreviation says."""
        head, args = (t.head, t.args) if t.kind == "app" else (t, [])
        if head.kind == "name" and (found := self.meanings(head.text, t)) and found[0][0][0] == "decl":
            a = found[0][0][1]
            if a.kind == "def" and len(a.clauses) == 1 and len(a.clauses[0][0]) == len(args):
                names = {p[2].text: x[2] for p, x in zip(a.clauses[0][0], args)}
                return self.replaced(a.clauses[0][1], names, a.module)
        return t

    def replaced(self, x, names, module):
        """`x` with its variables filled in. Its other names keep the meaning
        that they have in `module`."""
        if isinstance(x, Node):
            if x.kind == "name" and x.text in names:
                return names[x.text]
            if x.kind == "name" and (first := x.text.split(".")[0]) and first in names:
                y = names[first]
                for f in x.text.split(".")[1:]:
                    y = Node("name", y.line, text=f"{y.text}.{f}", paren=False, module=getattr(y, "module", None)) if y.kind == "name" else Node("project", x.line, value=y, field=f)
                return y
            if x.kind in ("pi", "sigma", "lambda", "let", "do", "elim"):
                names = self.captured(x, names)
            y = Node(x.kind, x.line, **{k: self.replaced(v, names, module) for k, v in x.__dict__.items() if k not in ("kind", "line", "paren", "module")})
            y.paren, y.module = x.paren, getattr(x, "module", None) or module
            return y
        if isinstance(x, (list, tuple)):
            return type(x)(self.replaced(y, names, module) for y in x)
        if isinstance(x, syntax.Binder):
            return syntax.Binder(x.names, self.replaced(x.type, names, module), x.mode)
        return x

    def captured(self, x, names):
        self.fail(x, "an abbreviation that binds names")

    def signature(self, d):
        """Binders one by one, as (name or None, type, mode), and the result."""
        out = [(n, b.type, b.mode) for b in d.section for n in b.names]
        t = d.type
        least = max((sum(m == "explicit" for m, _, _ in ps) for ps, _, _, _ in d.clauses), default=0)
        while sum(m == "explicit" for _, _, m in self.pieces(t, [])[0]) < least and (u := self.last(t, self.unfolded)) is not t:
            t = u
        return self.pieces(t, out)

    def last(self, t, change):
        """`t` with its result changed, or `t` itself."""
        if t.kind == "pi" or t.kind == "infix" and t.op == "→":
            side = "result" if t.kind == "pi" else "right"
            new = self.last(getattr(t, side), change)
            if new is getattr(t, side):
                return t
            y = Node(t.kind, t.line, **{k: v for k, v in t.__dict__.items() if k not in ("kind", "line", "paren")})
            setattr(y, side, new)
            return y
        return change(t)

    @staticmethod
    def pieces(t, out):
        while True:
            if t.kind == "pi":
                out += [(n, b.type, b.mode) for b in t.binders for n in b.names]
                t = t.result
            elif t.kind == "infix" and t.op == "→":
                out.append((None, t.left, "explicit"))
                t = t.right
            else:
                return out, t

    def index_names(self, type):
        """The variables that say which member of an indexed type this is."""
        if type.kind != "app" or type.head.kind != "name":
            return []
        found = self.meanings(type.head.text, type)
        if not found or found[0][0][0] != "decl" or found[0][0][1].kind != "data" or found[0][0][1].type.kind == "app":
            return []
        return [a.text for _, _, a in type.args if a.kind == "name"]

    def indexed(self, type, pattern, env):
        """A pattern. In the arm of an indexed type's constructor its own
        arguments stand for the size that the function was given."""
        text = self.pattern(pattern, env, self.head_type(type, self.module))
        names = self.index_names(type)
        if names and pattern.kind == "app":
            (d, c), = self.built(pattern, pattern.head.text, self.head_type(type, self.module))
            if self.constructor_holes(d, c) == [0] and len(names) == 1:
                size = self.name_apart(names[0], env)
                env.update({k: size for k, v in list(env.items()) if v == env.get(names[0])})
                text = text.replace("(_", f"({size}", 1)
        return text

    def function(self, d, name):
        """One `fn`. Clauses become a match on the columns that test something."""
        if len(d.clauses) == 1 and d.clauses[0][1].kind == "name" and d.clauses[0][1].text == "refl" and not any(
                m == "implicit" for m, _, _ in d.clauses[0][0]):
            params, result = self.signature(d)
            env = {}
            types, values = self.generics([syntax.Binder([n], t, m) for n, t, m in params], env)
            return f"{self.claim_heading(name, types, f"({', '.join(values)})" if values else '', self.expr(result, env))} {{ Refl() }}"
        self.function_name = d.name
        self.local_wants = {n: self.explicit(t, lambda t: self.head_type(t, d.module)) for n, t, _ in self.signature(d)[0] if n}
        section = sum(len(b.names) for b in d.section)
        params, result = self.signature(d)
        # A clause that did not parse must not go missing.
        for line, name, *why in self.source.skipped:
            if name == d.name:
                self.fail(line, f"{name}: {' '.join(why)}")
        if not d.clauses:
            self.fail(d.line, f"{d.name} has no body")
        patterns = [[a for m, _, a in ps if m == "explicit"] for ps, _, _, _ in d.clauses]
        count = len(patterns[0])
        if any(len(p) != count for p in patterns):
            self.fail(d.line, "clauses of different lengths")
        explicit = [i for i, p in enumerate(params) if p[2] == "explicit" and i >= section]
        if count > len(explicit):
            self.fail(d.line, f"{d.name} binds {count} of {len(explicit)} arguments")
        cut = explicit[count] if count < len(explicit) else len(params)
        rest, params = params[cut:], params[:cut]
        columns = [i for i in explicit[:count]]
        env, types, values = {}, [], []
        variable = lambda x: x.kind == "name" and (x.text == "_" or self.constructor(x.text, x) is None)
        # Implicit arguments that a clause takes apart are columns as well.
        hidden = [self.implicit_arguments(params, section, given) for given, _, _, _ in d.clauses]
        apart = sorted({i for h in hidden for i, x in h.items() if not variable(x)})
        columns += apart
        patterns = [p + [h.get(i, Node("name", d.line, text="_")) for i in apart] for p, h in zip(patterns, hidden)]
        count = len(columns)
        for i, (n, type, mode) in enumerate(params):
            if n is None or n == "_":
                rows = [p[columns.index(i)] for p in patterns] if i in columns else []
                n = next((x.text for x in rows if variable(x) and x.text != "_"), None)
                n = self.name_apart(n or "xyzuvw"[columns.index(i) % 6], {**env, **{m: m for m, _, _ in params if m}})
                params[i] = (n, type, mode)
            t = self.expr(type, env)
            shown = self.bind(n, env)
            if mode == "implicit" and t == "Sort":
                types.append(shown)
            elif mode == "instance":
                values.append(("inst " + shown, t))
            else:
                values.append((("{", shown) if mode == "implicit" else shown, t))
        out = self.expr(self.rebuild(rest, result), env)
        head = self.heading(name, types, values, out)
        want = self.result_type(self.rebuild(rest, result), self.module)
        tested = [k for k in range(count) if not all(variable(p[k]) for p in patterns)]
        bodies, around = [], self.locals
        self.inner_sizes = set()
        for (given, body, where, line), row, h in zip(d.clauses, patterns, hidden):
            inner = dict(env)
            shown = []
            for i, x in h.items():
                if variable(x) and x.text != "_":
                    inner[x.text] = env[params[i][0]]
            for k, x in enumerate(row):
                if variable(x) and x.text != "_":
                    inner[x.text] = env[params[columns[k]][0]]
            for k in tested:
                shown.append("_" if variable(row[k]) else self.indexed(params[columns[k]][1], row[k], inner))
            bodies.append((shown, body, inner, line, where.names if where else around))
        if not tested:
            if len(bodies) != 1:
                self.fail(d.line, "clauses that test nothing")
            _, body, inner, line, self.locals = bodies[0]
            self.find_triples(body)
            return head + " " + self.commented(line, self.braced(body if params else onward(body), inner, want))
        subject = [env[params[columns[k]][0]] for k in tested]
        rows = []
        for shown, body, inner, line, self.locals in bodies:
            self.no_action(body)
            self.find_triples(body)
            left = shown[0] if len(shown) == 1 else f"({', '.join(shown)})"
            rows.append(self.commented(line, f"{left} => {self.expr(body, inner, want)}"))
        on = subject[0] if len(subject) == 1 else f"({', '.join(subject)})"
        # Other arguments whose types mention the tested one or its size.
        first = params[columns[tested[0]]]
        sizes = {*self.index_names(first[1]), *self.inner_sizes, first[0]}
        moved = [env[n] for n, t, _ in params if n not in [params[columns[k]][0] for k in tested]
                 and any(x.kind == "name" and x.text in sizes - {n} for x in nodes(t))]
        if moved:
            # A match on several values moves them by itself.
            if len(subject) == 1:
                on += f" generalizing ({', '.join(moved)})"
        return f"{head} {{\nmatch {on} {{\n" + ",\n".join(rows) + "\n}\n}"

    def implicit_arguments(self, params, section, given):
        """What a clause says about implicit arguments, by their positions."""
        at = [i for i in range(section, len(params)) if params[i][2] != "explicit"]
        names, out, k = {params[i][0]: i for i in at}, {}, 0
        implicit = [(name, x) for m, name, x in given if m != "explicit"]
        # `{n}` is the implicit argument `n`, wherever it stands.
        alone = all(name is None and x.kind == "name" and x.text in names for name, x in implicit)
        for name, x in implicit:
            if name is None:
                name, k = x.text if alone else params[at[k]][0] if k < len(at) else None, k + 1
            if name not in names:
                self.fail(x, f"implicit argument {name}")
            k = max(k, at.index(names[name]) + 1)
            out[names[name]] = x
        return out

    @staticmethod
    def claim_heading(name, types, values, out):
        return f"theorem {name}" + (f"<{', '.join(types)}>" if types else "") + f"{values}: {out}"

    def heading(self, name, types, values, out):
        return f"fn {name}" + (f"<{', '.join(types)}>" if types else "") + self.parameters(values) + f" → {out}"

    @staticmethod
    def rebuild(rest, result):
        """The type of a function that still takes `rest`."""
        for n, type, mode in reversed(rest):
            if n is None and mode == "explicit":
                result = Node("infix", result.line, op="→", left=type, right=result)
            else:
                result = Node("pi", result.line, binders=[syntax.Binder([n], type, mode)], result=result)
        return result

    @staticmethod
    def parameters(values):
        """Join neighbours of one type, as in `(a, b: Nat)`."""
        out = []
        for name, type in values:
            hidden = isinstance(name, tuple)
            plain = name[1] if hidden else name
            if out and out[-1][1] == type and out[-1][2] == hidden and not plain.startswith("inst ") and not out[-1][0][0].startswith("inst "):
                out[-1][0].append(plain)
            else:
                out.append([[plain], type, hidden])
        shown = [f"{{ {', '.join(n)}: {t} }}" if h else f"{', '.join(n)}: {t}" for n, t, h in out]
        return f"({', '.join(shown)})" if shown else ""

    def bound(self, type, pattern):
        """The variables under a constructor in a pattern, with their types."""
        if pattern.kind != "app" or pattern.head.kind != "name" or not (c := self.constructor(pattern.head.text, pattern)) or c[0][0] is None:
            return []
        t, types, out = next(t for names, t, _ in c[0][0].members if c[0][1] in names), [], []
        while t.kind == "pi" or t.kind == "infix" and t.op == "→":
            types += [b.type for b in t.binders if b.mode == "explicit" for _ in b.names] if t.kind == "pi" else [t.left]
            t = t.result if t.kind == "pi" else t.right
        for type, (_, _, x) in zip(types, [a for a in pattern.args if a[0] == "explicit"]):
            out += [(x.text, type)] if x.kind == "name" and self.constructor(x.text, x) is None else self.bound(type, x)
        return out

    def lift(self, d, where, given):
        """Turn a function's local ones into neighbours that take the outer
        arguments they mention."""
        params, _ = self.signature(d)
        shown = [t for _, t, mode in params if mode == "explicit"]
        params = params + [(n, t, "explicit") for t, (_, _, x) in zip(shown[sum(len(b.names) for b in d.section if b.mode == "explicit"):], [a for a in given if a[0] == "explicit"])
                           for n, t in self.bound(t, x)]
        self.around = {n for n, _, _ in params if n}
        where.names, out = where.names if isinstance(getattr(where, 'names', None), dict) else {}, []
        for w in where.decls:
            w.module = self.module
            # What the function unfolds is open in its local ones too.
            w.unfolding = [*dict.fromkeys([*d.unfolding, *w.unfolding])]
            outer = self.outer(params, self.free(w), w, given)
            space, name = self.path(d)
            full = f"{name}_{w.name}"
            while (space, full) in self.lifted:
                full += "'"
            self.lifted.add((space, full))
            where.names[w.name] = (full, outer)
            out.append((space, self.function(w, full)))
        return out

    def free(self, w):
        """What a local function mentions and doesn't bind."""
        text = lambda x: {y.text.split(".")[0] for y in nodes(x) if y.kind == "name"}
        own = {n for n, _, _ in self.pieces(w.type, [])[0] if n}
        inner = set()
        for given, body, where, _ in w.clauses:
            inner |= text([body, where]) - text([p[2] for p in given])
        if clash := own & inner & {n for n, _, mode in self.signature(w)[0] if mode == "explicit"} & set(getattr(self, "around", ())):
            self.fail(w.line, f"{w.name} hides {', '.join(sorted(clash))}")
        return (text(w.type) - own) | inner

    def outer(self, params, used, w, given):
        """The outer arguments that a local function takes."""
        out = [(n, t) for n, t, mode in params if n in used and mode == "explicit"]
        w.section = [syntax.Binder([n], t, "explicit") for n, t in out]
        return [n for n, _ in out]

    # --- equality tests

    def equality(self, d):
        """Upstream derives these from a proof that equality is decidable."""
        type = d.type
        while type.kind == "pi":
            type = type.result
        type = type.args[0][2]
        head = type.head if type.kind == "app" else type
        found = self.world.meanings(self.module, head.text)[0][0] if head.kind == "name" else None
        if found and found[0] == "outside":
            # The hand-written base has the one for lists and options.
            return [], None
        if not found or found[0] != "decl" or found[1].kind == "def":
            self.fail(d.line, f"equality on {head}")
        t = found[1]
        types, values = [], []
        for b, kind in zip([b for b in t.params for _ in b.names], self.parameter_kinds(t)):
            (types if kind == "<" else values).append(b)
        tn, vn = [n for b in t.params if b in types for n in b.names], [n for b in t.params if b in values for n in b.names]
        type_name = self.reference(t, {}, d)
        full = type_name + (f"<{', '.join(tn)}>" if tn else "") + (f"({', '.join(vn)})" if vn else "")
        given = ", ".join([f"inst d{n}: DecidableEq<{n}>" for n in tn]
                          + [f"{{ {n}: {self.expr(b.type, {})} }}" for b in t.params if b in values for n in b.names])
        over = (f"<{', '.join(tn)}>" if tn else "") + (f"({given})" if given else "")
        given = given + ", " if given else ""
        over = over + " " if over else ""
        self.reach(t)
        space, gen = type_name, f"<{', '.join(tn)}>" if tn else ""
        if t.kind == "record":
            tests = [f"beq(a.{self.field(n)}, b.{self.field(n)})" for n in self.fields_of(t)]
            return [(space, f"fn same{gen}({given}a, b: {full}) → Bool {{ {' && '.join(tests)} }}")], f"instance{over or ' '}DecidableEq<{full}> {{ beq := {space}::same }}"
        members = [(c, type) for names, type, _ in t.members for c in names]
        if all(type.kind == "name" for _, type in members):
            self.imports.add("x86::Std::Nat")
            rows = ",\n".join(f"{ident(c)} => {i}" for i, (c, _) in enumerate(members))
            return [(space, f"fn position{gen}({given}x: {full}) → Nat {{\nmatch x {{\n{rows}\n}}\n}}")], \
                f"instance{over or ' '}DecidableEq<{full}> {{ beq := |a, b| beq({space}::position(a), {space}::position(b)) }}"
        rows = []
        for c, type in members:
            n = 0
            while type.kind == "pi" or type.kind == "infix" and type.op == "→":
                n += sum(len(b.names) for b in type.binders) if type.kind == "pi" else 1
                type = type.result if type.kind == "pi" else type.right
            left, right = [f"x{i}" for i in range(n)], [f"y{i}" for i in range(n)]
            test = " && ".join(f"beq({x}, {y})" for x, y in zip(left, right)) or "true"
            show = lambda xs: f"({', '.join(xs)})" if xs else ""
            rows.append(f"({ident(c)}{show(left)}, {ident(c)}{show(right)}) => {test}")
        rows.append("(_, _) => false")
        return [(space, f"fn same{gen}({given}a, b: {full}) → Bool {{\nmatch (a, b) {{\n" + ",\n".join(rows) + "\n}\n}")], \
            f"instance{over or ' '}DecidableEq<{full}> {{ beq := {space}::same }}"

    # --- the file

    def file(self, commit):
        blocks, refused = [], []
        for d in self.closure.need[self.module]:
            try:
                blocks += self.declaration(d)
            except Unsupported as e:
                refused.append(str(e) if ":" in str(e) else f"{self.module}:{d.line}: {e}")
        self.missing = []
        if refused:
            if not self.partial:
                raise Unsupported("\n".join(refused))
            self.missing = refused
        return self.assemble(blocks, commit)

    def declaration(self, d):
        """The pieces of Heather that one declaration becomes, with their namespaces."""
        self.current = d
        self.triples = set()
        doc = [f"// {c}".rstrip() for c in d.doc]
        for k in range(d.line - len(d.doc), d.line):
            self.used_comments.add(k)
        if d.kind != "def":
            self.space = self.path(d)[0]
            made = [(self.space, self.data(d))]
        elif is_discrete(d):
            self.space = None
            self.imports.add(BASIC)
            helpers, instance = self.equality(d)
            if instance is None:
                return []
            made = [*helpers, (None, instance)]
        elif d.instance:
            self.fail(d.line, f"instance {d.name}")
        elif d.name == "◌>>◌" or d.name == "◌>>=◌" and "bind" in self.source.by_name:
            return []
        else:
            space, name = self.path(d)
            self.space = space
            made = []
            for given, _, where, _ in d.clauses:
                if where:
                    made += self.lift(d, where, given)
            made.append((space, self.function(d, name)))
            self.locals = {}
        left = [c for k, c in sorted(self.source.comments.items())
                if d.line <= k <= d.last and k not in self.used_comments and c[0]]
        for k in range(d.line, d.last + 1):
            self.used_comments.add(k)
        doc += [f"// {c[0]}" for c in left]
        made[0] = (made[0][0], "\n".join(doc + [made[0][1]]))
        return made

    def assemble(self, blocks, commit):
        out, inside = [], None
        for space, text in blocks:
            if space != inside:
                if inside:
                    out.append("}\n" * len(inside.split("::")))
                if space:
                    out += [f"namespace {name} {{" for name in space.split("::")]
                inside = space
            out.append(text + "\n")
        if inside:
            out.append("}\n" * len(inside.split("::")))
        # Instances are found through imports, so bring in the ones upstream names.
        for targets in self.source.scope.values():
            for path, old in targets:
                t = self.world.target(path, old)
                if t and t[0] == "decl" and t[1].instance:
                    if t[1].module in BY_HAND:
                        self.imports.add("x86::" + "::".join(t[1].module.split(".")[1:]))
                    elif t[1] in self.closure.need.get(t[1].module, ()):
                        self.reach(t[1])
        header = [f"// {c}".rstrip() for c in self.source.header]
        header.append(f"// Translated from Rattle's {self.module.replace('.', '/')}.antt (commit {commit[:12]}) by")
        header.append("// scripts/rattle-import. Change the script, not this file.")
        if any(f"// {OURS}\n" in text for _, text in blocks):
            header.append(f"// What says \"{OURS}\" isn't upstream's proof. It comes from the script's folder `by-hand`.")
        me = "x86::" + "::".join(self.module.split(".")[1:])
        imports = [f"import {m};" for m in sorted(self.imports) if m != me]
        # These take the list first in std (`List::map(xs, f)`).
        for home, names in (("x86::Init::Basic", ("map",)),):
            for name in names:
                if me != home and home in self.imports and any(re.search(rf"(?<![\w:])List::{name}\b", text) for _, text in blocks):
                    self.chosen[f"List::{name}"] = home
        for home in sorted(set(self.chosen.values())):
            names = ", ".join(sorted(p for p, h in self.chosen.items() if h == home))
            imports.append(f"import {home}::{{{names}}};")
        return "\n".join(header) + "\n" + "\n".join(imports) + "\n\n" + "\n".join(out)
