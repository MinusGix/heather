"""Print Rattle's proofs about its x86 model as Heather.

Statements are translated like any other type. A proof keeps its shape down to
the equations: a chain of rewriting steps, a congruence or a call of one of
upstream's solvers becomes one call of the tactic `ground`, which gets the
facts that the step names and the functions that upstream unfolds there. The
kernel checks the result, so a wrong guess here can only fail."""
import copy
import os
import re

import heather
import syntax
from heather import BY_HAND, Emitter, ident, nodes
from syntax import Binder, Node, Unsupported

# How `ground` reads the operations on words.
WORDS = ["Native::shr_number", "Native::shift_number", "Native::bit_number", "Native::not_number"]
LIBRARY = "x86::Proofs::Native"
LAWS = "x86::Proofs::Laws"
EQUALITY = "x86::Proofs::Equality"
# Lemmas of upstream's own libraries -> the ones in our Native.hthr.
LEMMAS = {("native.Nat", n): "Native::" + n.replace("-", "_") for n in (
    "add-mod_right", "add-mul-mod_self_left", "add_assoc", "div-div-eq-div-mul", "div-eq_of_lt", "div-le_self", "min-eq_left",
    "min-eq_right", "mod-add-div", "mod-eq_of_lt", "mod-lt", "one-le-pow", "pow-le-pow_right", "zero-mod")}
LEMMAS |= {("std.Bool", "and-false"): "Native::and_false", ("std.List", "append-nil"): "Native::append_nil",
           ("std.List", "append_assoc"): "Native::append_assoc", ("X86.Base.Prelude", "leb_iff"): "Native::leb_iff",
           ("X86.Base.Prelude", "ltb_iff"): "Native::ltb_iff", ("X86.Init.Basic", "ne_of_beq_false"): "Native::ne_of_beq_false",
           ("X86.Std.BitVec", "ext"): "Native::word_ext", ("X86.Std.BitVec", "toNat_lt"): "Native::toNat_lt",
           ("X86.Std.BitVec", "toNat_ofNat"): "Native::toNat_ofNat", ("X86.Std.Fin", "ext"): "Native::fin_ext"}
SOLVERS = {"cc", "grind_qf", "grind", "omega", "search", "assumption"}
STEPS = {"refl", "sym", "ap", "ap₂", "subst", "absurd", "rw", "simp", "false≢true"} | SOLVERS
CLAIMS = {"≡", "≢", "∈", "<", "≤", "↔"}
heather.FUNCTIONS.update(LEMMAS)
heather.FUNCTIONS["X86.Std.Nat", "beq"] = "same"
heather.FUNCTIONS["X86.Std.BitVec", "append"] = "BitVec::append"


# Where each declaration starts, its body starts and it ends. RATTLE_MARKS keeps
# them in the files, for tools that try the proofs one at a time.
MARKS = "\u0001", "\u0002", "\u0003"


def unmarked(text):
    return text if os.environ.get("RATTLE_MARKS") else re.sub("[\u0001-\u0003]", "", text)

# By default a chain of equations goes to `ground` as a whole, with the lemmas it
# names. These keep the steps of the chain. RATTLE_WRITTEN=all does so everywhere.
AS_WRITTEN = os.environ.get("RATTLE_WRITTEN") or {"X86.Proofs.Encode." + x for x in """
    Address.ofBytes_toBytes Address.run_parse Address.short_fits Complete.byLine_eq Complete.checked
    GetsBase.Undoes-evexTileRm GetsBase.Undoes-maskRm GetsBase.Undoes-opSizeOrByte
    GetsBase.Undoes-tileRm GetsBase.Undoes-widened GetsBase.Yields-opSizeOrByte
    GetsParts.Gives-narrowed GetsParts.Gives-needing GetsParts.Gives-require GetsValue.constant
    GetsValue.mask Parsed.always_lookup Parsed.vector_ends Portable.Somewhere-narrow Portable.narrow
    PutsAddress.Carries-mem PutsAddress.Puts-mem PutsAddress.Reads-mem PutsOperand.at_address
    PutsPrefix.Puts-cond PutsPrefix.Puts-embedded PutsPrefix.Puts-sae PutsPrefix.Twin-sae
    PutsRow.Puts-Row-sm3 PutsRule.Finds-test PutsRule.by_encoding PutsVector.mode
    Reads.Reads-consume Reads.Twin-same Rows.with_rax Select.candidates_eq Select.rowsAt_eq
    Sound.records Sound.rows_good Yields.Gets-last Yields.Gets-skip Yields.Ok-start Yields.Yields-of
    Yields.Yields-state
""".split()}
# These leave every equation to `ground`, also one that a lemma states.
ALL_GROUND = os.environ.get("RATTLE_GROUND") or {"X86.Proofs.Encode." + x for x in ["Feed.field_byte"]}


# Where a proof is about an instruction that only APX has, so that its list of old
# encodings is empty: the lemma and one of its arguments, or what the lemma is
# for. Upstream sees `[] ++ new` as `new`. Here the proof has to step over the
# empty list, as it does for other instructions.
ANEW = {"Gets-nddOperands_reg": 3, "Gets-nddOperands_mem": 3, "Undoes-dfv": 2}


def promoted(x):
    """`x` with `right` before what it proves about the encodings."""
    x = copy.deepcopy(x)
    for y in nodes(x):
        if y.kind == "app" and y.head.kind == "name" and y.head.text == "pure":
            y.args[1] = (*y.args[1][:2], stepped(y.args[1][2]))
            return x
    if x.kind == "lambda" and not any(y.kind == "app" and y.head.kind == "name" and y.head.text == "step" for y in nodes(x)):
        x.body = stepped(x.body)
    return x


def stepped(x):
    hole = "explicit", None, Node("name", x.line, text="_")
    return Node("app", x.line, head=Node("name", x.line, text="right"), args=[hole, ("explicit", None, x)])


# Rows of the opcode maps that are too much for one theorem: each line gets its own.
SPLIT = {"X86.Proofs.Encode.Terms.Lines.Map4.encodes-row046x", "X86.Proofs.Encode.Terms.Lines.Map4.encodes-row048x",
         "X86.Proofs.Encode.Terms.Lines.Map0F.encodes-row0F0x"}


def by_line(name, text):
    """The theorem of a row, `Every(P, row) { added(first, added(…, nil)) }`, with a theorem for each line."""
    statement, proof = text.removeprefix(MARKS[0]).split(MARKS[1])
    # Splits at the first comma that belongs to the call.
    lines, rest, call = [], proof.strip().removeprefix("{").removesuffix(MARKS[2]).strip().removesuffix("}").strip(), "Tactic::added("
    while rest.startswith(call):
        rest, depth = rest[len(call):-1], 0
        for i, c in enumerate(rest):
            depth += (c in "([{") - (c in ")]}")
            if c == "," and depth == 0:
                break
        lines.append(rest[:i])
        rest = rest[i + 1:].strip()
    said = re.search(r"theorem \w+: Every\((.*), ([\w:]+)\)$", statement.strip())
    out = [marked(f"theorem {name}_{i}: Members::At({said[1]}, {said[2]}, {i}) {{ {x} }}") for i, x in enumerate(lines)]
    for i in reversed(range(len(lines))):
        rest = f"{call}{name}_{i}, {rest})"
        if i and i % 20 == 0:
            out.append(marked(f"theorem {name}_from{i}: Every({said[1]}, Members::from({said[2]}, {i})) {{ {rest} }}"))
            rest = f"{name}_from{i}"
    return "\n\n".join([*out, f"{MARKS[0]}{statement}{MARKS[1]} {{ {rest} }}{MARKS[2]}"])


def is_proof_module(name):
    return name.startswith("X86.Proofs")


def is_path(x):
    """`λ i. …` with `i` along a proof of equality."""
    names = [n for ns, t in x.binders for n in ns if t is None]
    return bool(names) and names[-1] in ("i", "j") and x.binders[-1][1] is None and any(
        y.kind == "app" and y.args and y.args[-1][2].kind == "name" and y.args[-1][2].text == names[-1] for y in nodes(x.body))


def by_hand():
    """Declarations in `by-hand/` that we write ourselves: `// X86.Module.name`, then Heather.
    What starts with `{` is only the proof."""
    out = {}
    folder = os.path.join(os.path.dirname(os.path.abspath(__file__)), "by-hand")
    for where, _, files in sorted(os.walk(folder)):
        for file in sorted(files):
            name = None
            with open(os.path.join(where, file), encoding="utf-8") as f:
                for line in f:
                    m = re.match(r"// (X86\.\S+)$", line)
                    if m:
                        name = m.group(1)
                        out[name] = ""
                    elif name:
                        out[name] += line
    return {k: v.strip() for k, v in out.items()}


def strays(world):
    """What is in `by-hand/` for a name that upstream doesn't have. A local
    function goes by ours: that of its owner, `_`, and its own."""
    for key in by_hand():
        module, _, name = key.rpartition(".")
        known = world.source(module).by_name if module in world.files else {}
        if name not in known and not any(name.startswith(ident(n.rpartition("-")[2]) + "_") for n in known):
            yield f"{key} names nothing"


def declarations(text):
    """Split Heather text into declarations, each with the comment above it."""
    out, comment = [], []
    for line in text.split("\n"):
        if line.startswith("//"):
            comment.append(line)
        elif re.match(r"(theorem|fn|struct|inductive) ", line):
            out.append([*comment, line])
            comment = []
        else:
            out[-1] += [*comment, line]
            comment = []
    return ["\n".join(x).strip() for x in out]


def marked(text):
    """A declaration of ours with [MARKS]. The body of a theorem is its last
    group of braces."""
    begin = re.search(r"(?m)^[^/]", text).start()
    if not text.startswith("theorem", begin):
        return MARKS[0] + text + MARKS[2]
    depth, start = 0, None
    for i, c in enumerate(text):
        if i >= begin and c in "({[":
            if depth == 0 and c == "{":
                start = i
            depth += 1
        elif i >= begin and c in ")}]":
            depth -= 1
    return MARKS[0] + text[:start].rstrip() + MARKS[1] + " " + text[start:] + MARKS[2]


def mentions(x, name):
    """Whether an expression uses `name` from outside it."""
    if isinstance(x, Node):
        if x.kind == "lambda" and any(name in names for names, _ in x.binders):
            return False
        if x.kind == "name":
            return x.text.split(".")[0] == name
        return any(mentions(v, name) for k, v in x.__dict__.items() if k not in ("kind", "line", "paren"))
    return isinstance(x, (list, tuple)) and any(mentions(y, name) for y in x)


def settle(source):
    """Upstream has instance arguments `⦃ok : So b⦄` for checks that evaluation
    settles. Heather gets `(ok : b ≡ true)`, and `refl` at each call."""
    for d in source.decls:
        found = []
        for x in nodes(d.type):
            if x.kind != "pi":
                continue
            for i, b in enumerate(x.binders):
                t = b.type
                if b.mode == "instance" and t.kind == "app" and t.head.kind == "name" and t.head.text == "So":
                    test = t.args[0][2]
                    x.binders[i] = Binder(b.names, Node("infix", t.line, op="≡", left=test, right=Node("name", t.line, text="true")), "explicit")
                    found += b.names
        if not found:
            continue
        d.settled = True
        for k, (given, body, *rest) in enumerate(d.clauses):
            given = [("explicit" if m == "instance" else m, n, x) for m, n, x in given]
            for x in nodes(body):
                for i, (m, n, a) in enumerate(x.args if x.kind == "app" else ()):
                    if a.kind == "app" and a.head.kind == "name" and a.head.text == "so":
                        x.args[i] = (m, n, a.args[1][2])
            d.clauses[k] = (given, body, *rest)


class Prover(Emitter):
    """One file of proofs."""
    partial = True
    bare = False

    def __init__(self, world, closure, module):
        super().__init__(world, closure, module)
        self.opened, self.unfolds, self.typing, self.most = [], {}, {}, {}
        source = world.source("X86.Proofs.Encode.GetsField")
        if not getattr(source, "settled", False):
            source.settled = True
            settle(source)

    # --- the shapes of types, as far as they are written down
    #
    # `x.2` is a part of a flat tuple `(a, b, c, d)`, and `x.1` its second part.
    # In `(a, (b, c))` the same `x.1` is all that follows `a`.

    def scan(self, d):
        """Note the types of a function's variables, and which parts it uses."""
        self.typing, self.most = {}, {}
        # A claim that is false. `⊥` as an argument stays a type without values.
        for x in [y for t in (d.type, *(c[1] for c in d.clauses)) if t is not None for y in [t, *nodes(t)]]:
            ends = [x.right] if x.kind == "infix" and x.op == "→" else [x.result] if x.kind == "pi" else []
            for y in ends + [c[1] for c in d.clauses]:
                if y.kind == "name" and y.text == "⊥":
                    y.text = "Void"
        def note(n, t):
            if n not in (None, "_"):
                self.typing[n] = t if n not in self.typing else self.typing[n] if t is None or self.typing[n] is not None else t
        try:
            params, _ = self.signature(d)
        except Unsupported:
            params = []
        for n, t, _ in params:
            note(n, t)
        shown = [t for _, t, mode in params if mode == "explicit"]
        for given, body, where, _ in d.clauses:
            for t, x in zip(shown[sum(len(b.names) for b in d.section if b.mode == "explicit"):], [x for m, _, x in given if m == "explicit"]):
                self.note_pattern(x, t, note)
            for x in nodes(body):
                if x.kind in ("pi", "sigma", "lambda"):
                    for b in x.binders:
                        ns, t = (b.names, b.type) if isinstance(b, Binder) else b
                        for n in ns:
                            note(n, t)
                elif x.kind == "let":
                    t = x.type or self.type_of(x.value)
                    self.note_pattern(x.name if isinstance(x.name, Node) else Node("name", x.line, text=x.name), t, note)
                elif x.kind == "name":
                    parts = x.text.split(".")
                    for k in range(1, len(parts)):
                        if parts[k].isdigit():
                            at = ".".join(parts[:k])
                            self.most[at] = max(self.most.get(at, 0), int(parts[k]))

    def note_pattern(self, x, t, note):
        if x.kind == "name":
            note(x.text, t)
        elif x.kind == "tuple" and t is not None:
            parts = self.chain(t)
            for k, y in enumerate(x.items):
                last = k == len(x.items) - 1
                self.note_pattern(y, (parts[k] if k < len(parts) else None) if not last or len(parts) == len(x.items) else None, note)

    def seen_through(self, t, depth=0):
        """A type without the abbreviations at its head."""
        while t is not None and t.kind in ("app", "name") and depth < 8:
            try:
                u = self.unfolded(t)
            except Unsupported:
                return t
            if u is t:
                return t
            t, depth = u, depth + 1
        return t

    def chain(self, t):
        """The types of a flat tuple's parts."""
        t, out = self.seen_through(t), []
        while True:
            if t.kind == "sigma":
                out += [b.type for b in t.binders for _ in b.names]
                t = t.result
            elif t.kind == "infix" and t.op == "×":
                out.append(t.left)
                t = t.right
            else:
                return out + [t]
            if t.paren:
                return out + [t]

    def type_of(self, x):
        """The type of an expression with its variables left as they are, or None."""
        if x.kind == "name":
            first, *fields = x.text.split(".")
            if first in self.typing:
                t = self.typing[first]
            else:
                try:
                    found = self.meanings(x.text, x)
                except Unsupported:
                    return None
                if len(found) != 1 or found[0][0][0] != "decl" or found[0][0][1].kind != "def":
                    return None
                t, fields = self.placed(found[0][0][1].type, found[0][0][1].module), found[0][1]
            for f in fields:
                t = self.part_type(t, f)
            return t
        if x.kind == "app":
            t = self.type_of(x.head)
            for mode, _, _ in x.args:
                if mode != "explicit":
                    continue
                t = self.after(t)
            return t
        if x.kind == "project":
            return self.part_type(self.type_of(x.value), x.field)
        if x.kind in ("let", "unfold"):
            return self.type_of(x.body)
        return None

    def placed(self, t, module):
        if module == self.module:
            return t
        try:
            return self.replaced(t, {}, module)
        except Unsupported:
            return None

    def after(self, t):
        """The type of a function's value at one more argument."""
        while t is not None:
            if t.kind == "infix" and t.op == "→":
                return t.right
            if t.kind == "pi":
                for k, b in enumerate(t.binders):
                    if b.mode == "explicit":
                        rest = [Binder(b.names[1:], b.type, b.mode)] if b.names[1:] else []
                        rest += t.binders[k + 1:]
                        return Node("pi", t.line, binders=rest, result=t.result) if rest else t.result
                t = t.result
                continue
            u = self.seen_through(t)
            if u is t:
                return None
            t = u
        return None

    def part_type(self, t, field):
        if t is None:
            return None
        while t.kind == "pi" and all(b.mode != "explicit" for b in t.binders):
            t = t.result
        if field.isdigit():
            parts = self.chain(t)
            return parts[int(field)] if int(field) < len(parts) and len(parts) > 1 else None
        d = self.head_type(self.seen_through(t), getattr(t, "module", None) or self.module)
        if d is None or d.kind != "record" or field not in self.fields_of(d):
            return None
        return self.placed(next(t for names, t, _ in d.members if field in names), d.module)

    def part(self, t, field, at=None):
        """How Heather gets at a part of a tuple."""
        if not field.isdigit():
            return ident(field)
        k = int(field)
        while t is not None and t.kind == "pi" and all(b.mode != "explicit" for b in t.binders):
            t = t.result
        size = len(self.chain(t)) if t is not None else 0
        if size < 2:
            size = max(self.most.get(at, 0), k, 1) + 1
        return ".".join(["snd"] * k + (["fst"] if k < size - 1 else []))

    def fields_text(self, first, fields):
        t, at, out = self.typing.get(first), first, ""
        if t is None and first not in self.typing and fields:
            t = self.type_of(Node("name", 0, text=first))
        for f in fields:
            out += "." + self.part(t, f, at)
            t, at = self.part_type(t, f), f"{at}.{f}"
        return out

    def e_project(self, x, env, want):
        value = f"({self.inferred(x.value, env)})" if self.step(x.value, env) else self.atom(x.value, env)
        return f"{value}.{self.part(self.type_of(x.value), x.field)}"

    def inferred(self, x, env):
        """A step with equations here has to say itself what it proves."""
        if x.kind == "infix" and x.op == "∙":
            return self.path_step("then", self.inferred(x.left, env), self.inferred(x.right, env))
        if x.kind == "tuple":
            return f"({', '.join(self.inferred(y, env) for y in x.items)})"
        step, args = self.step(x, env), [a for m, _, a in x.args if m == "explicit"] if x.kind == "app" else []
        if step == "sym" and len(args) == 1:
            return self.path_step("back", self.inferred(args[0], env))
        if step == "ap" and len(args) == 2:
            return self.path_step("along", self.expr(args[0], env), self.inferred(args[1], env))
        if step == "subst" and len(args) == 3:
            return self.path_step("carry", self.expr(args[0], env), self.inferred(args[1], env), self.inferred(args[2], env))
        if step in ("rw", "simp") and len(args) == 3 and args[1].kind == "name" and args[1].text == "at":
            names = [self.reference(e, env, x) for d in self.opened for e in self.unfoldings(d)]
            self.imports |= {"std::tactic::ground", LAWS, EQUALITY}
            parts = [*dict.fromkeys([*self.rules(args[0], env), *names]), f"at = {self.inferred(args[2], env)}"]
            return f"by ground({', '.join(parts)})"
        return self.expr(x, env)

    def path_step(self, step, *args):
        self.imports |= {"std::tactic::ground", LAWS}
        return f"Path::{step}({', '.join(args)})"

    def captured(self, x, names):
        bound = {n for b in getattr(x, "binders", ()) for n in (b.names if isinstance(b, Binder) else b[0])}
        if x.kind == "let":
            bound |= {y.text for y in nodes(x.name) if y.kind == "name"} if isinstance(x.name, Node) else {x.name}
        if x.kind == "elim":
            bound |= {y.text for a in x.arms for y in nodes(a[0]) if y.kind == "name"}
        free = {y.text.split(".")[0] for v in names.values() for y in nodes(v) if y.kind == "name"}
        if bound & free:
            self.fail(x, "an abbreviation that captures a name")
        return {k: v for k, v in names.items() if k not in bound}

    def lift(self, d, where, given):
        """A local function also takes what the local functions that it uses
        take, and comes after them."""
        names = {w.name: w for w in where.decls}
        uses = {w.name: self.free(w) for w in where.decls}
        shared = {id(b) for b in d.section}
        for used in uses.values():
            # A neighbour in the same section takes the section's arguments.
            for n in list(used):
                other = self.source.by_name.get(n)
                if other is not None:
                    used |= {m for b in other.section if id(b) in shared for m in b.names}
        order, seen = [], set()
        def visit(n):
            if n not in seen:
                seen.add(n)
                for m in names:
                    if m in uses[n]:
                        visit(m)
                order.append(names[n])
        for n in names:
            visit(n)
        changed = True
        while changed:
            changed = False
            for n in names:
                more = set().union(*(uses[m] for m in names if m in uses[n])) - uses[n]
                if more:
                    uses[n] |= more
                    changed = True
        self.needed = uses
        where.decls = order
        outer = self.locals
        try:
            where.names = self.locals = {**outer}
            made = super().lift(d, where, given)
        finally:
            self.locals = outer
        text = self.hand.get(f"{d.module}.{d.name}")
        if text is None:
            return made
        # A proof of ours may not need the original's local functions.
        kept = []
        for space, part in reversed(made):
            names = re.findall(r"(?m)^[\u0001-\u0003]?(?:theorem|fn) ([\w']+)", part)
            if not names or any(re.search(rf"\b{re.escape(n)}\b", text) for n in names):
                kept.insert(0, (space, part))
                text += part
        return kept

    def head_type(self, type, module):
        # What a function gives, for `λ x. record { … }`.
        while type is not None and (type.kind == "pi" or type.kind == "infix" and type.op == "→"):
            type = type.result if type.kind == "pi" else type.right
        return super().head_type(type, module) if type is not None else None

    def no_action(self, *xs):
        pass

    def bound(self, type, pattern):
        if pattern.kind == "name":
            return [(pattern.text, type)] if pattern.text != "_" and self.constructor(pattern.text, pattern) is None else []
        if pattern.kind == "infix" and pattern.op == "∷":
            t = self.seen_through(type)
            inner = t.args[0][2] if t.kind == "app" and t.args else None
            return (self.bound(inner, pattern.left) if inner else []) + self.bound(type, pattern.right)
        if pattern.kind == "tuple":
            return [y for t, x in zip(self.chain(type), pattern.items) for y in self.bound(t, x)]
        return super().bound(type, pattern)

    def outer(self, params, used, w, given):
        """Proofs mention implicit arguments too, and types mention more."""
        # A clause has its own names for some arguments, and shapes for others.
        explicit = iter([x for m, _, x in given if m == "explicit"])
        sections = {n for b in self.current.section for n in b.names} if self.current else set()
        renamed, dropped = {}, set()
        for k, (n, _, mode) in enumerate(params):
            if mode == "explicit" and n not in sections and (x := next(explicit, None)) is not None:
                if n and not (x.kind == "name" and x.text in (n, "_")):
                    renamed[n] = x
                    dropped.add(k)
        out, seen = [], set()
        for k, (n, t, mode) in reversed(list(enumerate(params))):
            if n and n not in seen and k not in dropped:
                seen.add(n)
                out.append((n, self.replaced(t, renamed, None) if renamed else t, mode))
        params = out[::-1]
        known = {n: t for n, t, _ in params}
        used = used | self.needed.get(w.name, set())
        todo, need = [n for n in used if n in known], set()
        while todo:
            n = todo.pop()
            if n not in need:
                need.add(n)
                todo += [y for x in nodes(known[n]) if x.kind == "name" and (y := x.text.split(".")[0]) in known]
        own = {n for n, _, _ in self.pieces(w.type, [])[0]}
        for n in sorted(need & own):
            w.type = self.renamed(w.type, n, n + "'")
        w.section, names = [], []
        for n, t, mode in params:
            type = t.kind == "app" and self.is_type(t)
            if mode == "instance":
                if any(x.kind == "name" and x.text in need for x in nodes(t)):
                    w.section.append(Binder([n], t, "instance"))
            elif n in need:
                w.section.append(Binder([n], t, "implicit" if type and mode == "implicit" else "explicit"))
                if not (type and mode == "implicit"):
                    names.append(n)
        return names

    def renamed(self, t, old, new):
        """A function type with one of its arguments called something else."""
        if t.kind == "infix" and t.op == "→":
            return Node("infix", t.line, op="→", left=t.left, right=self.renamed(t.right, old, new))
        if t.kind != "pi":
            return t
        if not any(old in b.names for b in t.binders):
            return Node("pi", t.line, binders=t.binders, result=self.renamed(t.result, old, new))
        out, names = [], {}
        for b in t.binders:
            type = self.replaced(b.type, names, self.module)
            if old in b.names:
                names = {old: Node("name", t.line, text=new)}
            out.append(Binder([new if n == old else n for n in b.names], type, b.mode))
        return Node("pi", t.line, binders=out, result=self.replaced(t.result, names, self.module))

    # --- what is a claim

    def is_claim(self, t, module, depth=0):
        while t.kind in ("pi", "let") or t.kind == "infix" and t.op == "→":
            t = t.result if t.kind == "pi" else t.body if t.kind == "let" else t.right
        if t.kind == "infix":
            return t.op in CLAIMS or t.op in ("×", "⊎") and self.is_claim(t.right, module, depth)
        if t.kind == "prefix":
            return t.op == "¬"
        if t.kind == "sigma":
            return self.is_claim(t.result, module, depth)
        head = t.head if t.kind == "app" else t
        if head.kind != "name":
            return False
        if head.text == "⊥":
            return True
        try:
            found = self.world.meanings(module, head.text)
        except Unsupported:
            return False
        if not found:
            # A type variable: whatever it stands for, only its value matters.
            return head.text[:1].isupper() and len(head.text) == 1
        d = found[0][0][1] if found[0][0][0] == "decl" else None
        if d is None or depth > 6:
            return False
        if d.kind == "record":
            return is_proof_module(d.module) and bool(d.members) and self.is_claim(d.members[-1][1], d.module, depth + 1)
        if d.kind == "data":
            return d.type.kind != "app" and is_proof_module(d.module) or d.name == "◌∈◌"
        if self.is_type(d.type) and d.clauses:
            return self.is_claim(d.clauses[0][1], d.module, depth + 1)
        return False

    # --- names to unfold

    def unfoldings(self, d):
        if id(d) not in self.unfolds:
            self.unfolds[id(d)] = d, self.unfoldings_of(d)
        return self.unfolds[id(d)][1]

    def unfoldings_of(self, d):
        out = []
        def add(module, name, depth=0):
            if name.split(".")[-1][:1] == "◌" or depth > 3:
                return
            try:
                found = self.world.meanings(module, name)
            except Unsupported:
                return
            for f, rest in found:
                if f[0] != "decl" or rest or f[1].kind != "def" or self.is_type(f[1].type) or f[1].module in heather.BY_HAND:
                    continue
                e = f[1]
                if e.unfolding and e.type.kind == "app" and e.type.head.kind == "name" and e.type.head.text == "Unit":
                    for n in e.unfolding:
                        add(e.module, n, depth + 1)
                elif not self.is_claim(e.type, e.module) and e not in out:
                    out.append(e)
        for n in d.unfolding:
            add(d.module, n)
        # Upstream always sees through its abbreviations.
        todo, seen = [d, *out], set()
        while todo:
            e = todo.pop()
            if id(e) in seen or id(e) not in self.closure.edges:
                continue
            seen.add(id(e))
            for r in self.closure.edges[id(e)]:
                if r.kind == "def" and r.abbrev and not r.instance and r.name != "◌>>◌" and r.module not in heather.BY_HAND and r.clauses and not is_claimed(self, r) and r not in out:
                    if not self.is_type(r.type):
                        out.append(r)
                    todo.append(r)
        return out

    # --- equations

    def ground(self, facts, env, then=None, node=None):
        # A local equation is enough to rewrite the goal by itself.
        alone = then is not None and facts and all(f in env.values() for f in facts)
        names = [] if alone else [self.reference(e, env, node) for d in self.opened for e in self.unfoldings(d) if self.occurs(e)]
        parts = list(dict.fromkeys(facts)) + [n for n in dict.fromkeys(names) if n not in facts]
        if then is not None:
            parts.append(f"then = {then}")
        elif any(n.startswith("Bits::") for n in names):
            parts = WORDS + parts
        self.imports.add("std::tactic::ground")
        self.imports |= {LAWS, EQUALITY}
        return f"by ground({', '.join(parts)})"

    def occurs(self, d):
        """Whether anything that is translated mentions `d`. Else no goal does, and unfolding it is no use."""
        return d.module in BY_HAND or id(d) in self.closure.edges

    def items(self, x):
        return x.items if x.kind == "tuple" else [x]

    def rules(self, x, env):
        """The equations of `rw` or `simp`, as arguments of the tactic."""
        out = []
        for r in self.items(x):
            back = r.kind == "action"
            r = r.value if back else r
            if r.kind == "name" and r.text in self.source.rulesets:
                out += self.rules(self.source.rulesets[r.text], env)
                continue
            for f in self.facts(r, env):
                out.append(f"-{f}" if back else f)
        return out

    def step(self, x, env):
        """The name of the proof step that an expression is, or None."""
        head = x.head if x.kind == "app" else x
        if head.kind == "name" and head.text in STEPS and head.text not in env:
            return head.text
        return None

    def facts(self, x, env):
        """What a proof of an equation rests on."""
        if x.kind == "infix" and x.op == "∙":
            return self.facts(x.left, env) + self.facts(x.right, env)
        if x.kind == "unfold":
            return self.within(x, lambda: self.facts(x.body, env))
        if x.kind == "lambda":
            return self.along(x, env) if is_path(x) else []
        if x.kind == "tuple":
            return [f for y in x.items for f in self.facts(y, env)]
        if x.kind == "let" and not isinstance(x.name, Node):
            return self.facts(self.replaced(x.body, {x.name: x.value}, self.module), env)
        step, args = self.step(x, env), [a for m, _, a in x.args if m == "explicit"] if x.kind == "app" else []
        if step is None:
            if x.kind == "app" and x.head.kind == "name" and x.head.text.split(".")[-1] == "by_cases" and len(args) == 3:
                return self.under(args[0], "true", args[1], env) + self.under(args[0], "false", args[2], env)
            # What `id` leaves is evident once the rules around it are used.
            return [] if x.kind == "name" and x.text == "id" and x.text not in env else [self.barely(x, env)]
        if step == "refl":
            return []
        if step == "false≢true":
            return [f for a in args for f in self.facts(a, env)]
        if step in ("rw", "simp"):
            rest = args[2:] if len(args) > 2 and args[1].kind == "name" and args[1].text == "at" else args[1:]
            return self.rules(args[0], env) + [f for a in rest for f in self.facts(a, env)]
        if step in ("ap", "ap₂", "subst"):
            args = args[1:]
        return [f for a in args for f in self.facts(a, env)]

    def barely(self, x, env):
        """The lemma itself, not what `ground` makes of it."""
        bare, self.bare = self.bare, True
        try:
            return self.expr(x, env)
        finally:
            self.bare = bare

    def under(self, test, value, arm, env):
        """What an arm of `by_cases` rests on. The tactic does the case split."""
        if arm.kind != "lambda" or len(arm.binders) != 1 or len(arm.binders[0][0]) != 1:
            return [self.expr(arm, env)]
        name, env = arm.binders[0][0][0], dict(env)
        shown = self.bind(name, env) if name != "_" else "_"
        claim = f"{self.atom(test, env)} == {value}"
        return [f"|{shown}: {claim}| {f}" if re.search(rf"(?<![\w'.]){re.escape(shown)}(?![\w'])", f) else f for f in self.facts(arm.body, env)]

    def along(self, x, env):
        """The proofs that `λ i. …` applies to `i`, without it. A variable bound
        in between becomes a hole."""
        env = dict(env)
        names = [n for ns, _ in x.binders for n in ns]
        out = []
        def visit(y, bound):
            if isinstance(y, (list, tuple)):
                for z in y:
                    visit(z, bound)
                return
            if not isinstance(y, Node):
                return
            if y.kind == "app" and y.args and y.args[-1][2].kind == "name" and y.args[-1][2].text == names[-1]:
                rest = y.args[:-1]
                e = Node("app", y.line, head=y.head, args=rest) if rest else y.head
                out.extend(self.facts(self.holes(e, bound), env))
                return
            if y.kind == "lambda":
                bound = bound | {n for ns, _ in y.binders for n in ns}
            for k, v in y.__dict__.items():
                if k not in ("kind", "line", "paren"):
                    visit(v, bound)
        visit(x.body, frozenset())
        return out

    def holes(self, x, bound):
        if isinstance(x, Node):
            if x.kind == "name" and x.text.split(".")[0] in bound:
                return Node("name", x.line, text="_")
            y = Node(x.kind, x.line, **{k: self.holes(v, bound) for k, v in x.__dict__.items() if k not in ("kind", "line", "paren")})
            y.paren = x.paren
            return y
        return type(x)(self.holes(y, bound) for y in x) if isinstance(x, (list, tuple)) else x

    def within(self, x, f):
        """Run `f` with the functions of `unfold … in` open as well."""
        old = self.opened
        d = syntax.Decl("def", "?", x.line, [])
        d.module, d.unfolding = self.module, x.names
        self.opened = [*old, d]
        try:
            return f()
        finally:
            self.opened = old

    def states(self, x):
        """Whether `x` proves an equation or a comparison."""
        t = self.type_of(x)
        return t is not None and t.kind == "infix" and t.op in ("≡", "<", "≤", "≢")

    def plain(self, x, env):
        """Whether the claim of a proof can be read off the proof itself."""
        if x.kind == "infix":
            return x.op == "∙"
        if x.kind in ("name", "project"):
            return True
        if x.kind == "unfold":
            return self.plain(x.body, env)
        if x.kind == "lambda":
            return is_path(x) and len(x.binders) == 1
        if x.kind != "app":
            return False
        if self.step(x, env):
            args = [a for m, _, a in x.args if m == "explicit"]
            return self.step(x, env) not in ("rw", "simp", "absurd") or len(args) < 2 or args[1].kind == "name" and args[1].text == "at" \
                or self.plain(args[1], env)
        if x.head.kind == "name" and len(x.args) == 1 and x.args[0][2].kind == "name" and x.args[0][2].text == "_" and self.states(x):
            return True
        return x.head.kind == "name" and not any(self.step(y, env) or y.kind in ("lambda", "elim", "record", "tuple", "section", "let") or
                                                 y.kind == "name" and y.text == "_" for _, _, a in x.args for y in nodes(a))

    # --- expressions

    def apply_name(self, head, args, env, want):
        node = Node("app", head.line, head=head, args=args) if args else head
        step = self.step(node, env)
        if step is None and head.text not in env:
            found = self.meanings(head.text, head)
            if len(found) == 1 and found[0][0][0] == "decl" and getattr(found[0][0][1], "settled", False):
                d = found[0][0][1]
                if sum(m == "explicit" for m, _, _ in args) == sum(m == "explicit" for m, _, _ in d.clauses[0][0]) - 1:
                    args = args + [("explicit", None, Node("name", head.line, text="refl"))]
        if step is None:
            if head.text == "Void":
                return "Void"
            if head.text in ("List.head", "List.tail"):
                self.imports.add("x86::Std::List")
                return f"Member::head(_)" if head.text == "List.head" else f"Member::tail(_, _, {self.expr(args[0][2], env)})"
            if head.text == "◌≡◌" and len(args) == 3:
                a, b = (Emitter.e_tuple(self, x, env, None) if x.kind == "tuple" else self.atom(x, env) for _, _, x in args[1:])
                return f"{a} == {b}"
            if head.text.endswith("◌>>◌"):
                args = args or [("explicit", None, Node("name", head.line, text=n)) for n in ("first", "second")]
                if len(args) == 1:
                    self.fail(head, "half of `>>`")
                rest = Node("lambda", head.line, binders=[(["_"], None)], body=args[1][2])
                return self.apply_name(Node("name", head.line, text=head.text[:-4] + "◌>>=◌"), [args[0], ("explicit", None, rest)], env, want)
            about = args[1][2].text if head.text == "step" and len(args) == 4 and args[1][2].kind == "name" else head.text
            if len(args) == 4 and about in ANEW:
                k = ANEW[about]
                args = [*args[:k], ("explicit", None, promoted(args[k][2])), *args[k + 1:]]
            d = self.current
            count = len([1 for m, _, _ in d.clauses[0][0] if m == "explicit"]) if d is not None and d.clauses else 0
            given = len([1 for m, _, _ in args if m == "explicit"])
            if d is not None and head.text == d.name and given < count and head.text not in env:
                # Heather wants every argument of a recursive call.
                more = []
                for k in range(count - given):
                    more.append(self.name_apart("z", {**env, **{n: n for n in more}}))
                inner = {**env, **{n: n for n in more}}
                types = self.types_left(d, args, more, inner)
                args = args + [("explicit", None, Node("name", head.line, text=n)) for n in more]
                shown = [f"{n}: {t}" if t else n for n, t in zip(more, types)]
                return f"|{', '.join(shown)}| {super().apply_name(head, args, inner, want)}"
            bare, self.bare = self.bare, False
            text = super().apply_name(head, args, env, want)
            self.bare = bare
            if not bare and self.fused(d) and head.text not in env and args:
                t = self.type_of(node)
                if t is not None and t.kind == "infix" and t.op == "≡":
                    return self.ground([text], env, node=head)
            return text
        if step == "refl":
            return "Refl()"
        shown = [a for m, _, a in args if m == "explicit"]
        if self.written(self.current):
            if step == "sym" and len(shown) == 1:
                return self.path_step("back", self.expr(shown[0], env))
            if step == "ap" and len(shown) == 2:
                return self.path_step("along", self.expr(shown[0], env), self.expr(shown[1], env))
            if step == "subst" and len(shown) == 3:
                return self.path_step("carry", *(self.expr(a, env) for a in shown))
            if step in ("rw", "simp") and len(shown) == 2 and self.rules(shown[0], env):
                return self.ground(self.rules(shown[0], env), env, self.expr(shown[1], env, want), head)
        if step in ("rw", "simp") and len(shown) > 1 and not (shown[1].kind == "name" and shown[1].text == "at"):
            body = shown[1]
            if len(shown) > 2:
                body = Node("app", head.line, head=body, args=[("explicit", None, a) for a in shown[2:]])
            if not self.plain(body, env) and not (self.fused(self.current) and self.leaf(body, env)):
                rules = self.rules(shown[0], env)
                return self.ground(rules, env, self.expr(body, env, want), head) if rules else self.expr(body, env, want)
        if step == "ap" and len(shown) > 2:
            node = Node("app", head.line, head=head, args=[("explicit", None, a) for a in shown[:2]])
        return self.ground(self.facts(node, env), env, node=head)

    def fused(self, d):
        """Whether every equation in a proof is left to `ground`."""
        return d is not None and (ALL_GROUND == "all" or f"{d.module}.{d.name}" in ALL_GROUND)

    def leaf(self, x, env):
        """A lemma, or steps with lemmas, without cases of its own."""
        return not any(y.kind in ("elim", "record", "let") or y.kind == "lambda" and not is_path(y) for y in nodes(x)) \
            and (x.kind == "infix" or x.kind == "app" and bool(self.step(x, env) or self.states(x)))

    def written(self, d):
        """Whether the chains of equations in a proof stay as they are."""
        return d is not None and (AS_WRITTEN == "all" or f"{d.module}.{d.name}" in AS_WRITTEN)

    def types_left(self, d, args, more, env):
        """The types of the arguments that a call of `d` still takes."""
        params = [p for p in self.pieces(d.type, [])[0] if p[2] == "explicit"]
        given = [x for m, _, x in args if m == "explicit"]
        names = {p[0]: x for p, x in zip(params, given + [Node("name", d.line, text=n) for n in more]) if p[0]}
        out = []
        for _, t, _ in params[len(given):len(given) + len(more)]:
            try:
                out.append(self.expr(self.replaced(t, names, self.module), env))
            except Unsupported:
                out.append(None)
        return out

    def e_infix(self, x, env, want):
        if x.op == "∙":
            if self.written(self.current):
                return self.path_step("then", self.expr(x.left, env), self.expr(x.right, env))
            return self.ground(self.facts(x, env), env, node=x)
        if x.op in ("×", "⊎", "↔"):
            # `Pair<` could also start a comparison.
            self.imports.add(heather.BASIC)
            a, b = self.expr(x.left, env), self.expr(x.right, env)
            if x.op == "↔":
                return f"Pair::<{self.arrow(x.left, x.right, env)}, {self.arrow(x.right, x.left, env)}>"
            return f"{'Pair' if x.op == '×' else 'Sum'}::<{a}, {b}>"
        if x.op in ("⧺", "⸬"):
            args = [("explicit", None, x.left), ("explicit", None, x.right)]
            return self.apply_name(Node("name", x.line, text=f"◌{x.op}◌"), args, env, want)
        return super().e_infix(x, env, want)

    def arrow(self, a, b, env):
        return self.expr(Node("infix", a.line, op="→", left=a, right=b), env)

    def e_tuple(self, x, env, want):
        items = [self.expr(i, env) for i in x.items]
        out = items[-1]
        for i in reversed(items[:-1]):
            out = f"({i}, {out})"
        return out

    def arm(self, value, pattern, env):
        """In the arm of an indexed type's constructor its own argument stands
        for the size of the value, here as in a function's clauses."""
        type = self.typing.get(value.text) if value.kind == "name" else None
        return self.indexed(type, pattern, env) if type is not None else self.pattern(pattern, env)

    def indexed(self, type, pattern, env):
        text = super().indexed(type, pattern, env)
        sizes = [a.text for _, _, a in type.args if a.kind == "name" and a.text in env] if type.kind == "app" else []
        if len(sizes) != 1:
            return text
        # The same for a constructor further inside, such as a register's.
        for x in nodes(pattern):
            if x.kind != "app" or x.head.kind != "name":
                continue
            found = self.built(x, x.head.text, None) or []
            if len(found) != 1 or not found[0][0] or found[0][0].type.kind == "app" or self.constructor_holes(*found[0]) != [0]:
                continue
            start = self.constructor_name(*found[0]) + "(_"
            if text.count(start) != 1:
                continue
            size = self.name_apart(sizes[0], env)
            env.update({k: size for k, v in list(env.items()) if v == env.get(sizes[0])})
            text = text.replace(start, start[:-1] + size)
            self.inner_sizes.add(sizes[0])
        return text

    def matched(self, x, env):
        """`cases x (elim [P ↦ λ e. simp e t ..])`, where `x` is a variable,
        as the match on `x` that it stands for. None for anything else."""
        args = [a for _, _, a in x.args]
        if x.head.kind != "name" or x.head.text != "cases" or len(args) != 2 or args[0].kind != "name" or args[0].text not in env:
            return None
        if args[1].kind != "lambda" or args[1].body.kind != "elim" or args[1].binders != [(["case"], None)]:
            return None
        arms = []
        for pattern, body, line in args[1].body.arms:
            if body.kind != "lambda" or len(body.binders) != 1 or len(body.binders[0][0]) != 1:
                return None
            e, body = body.binders[0][0][0], body.body
            inner = [a for _, _, a in body.args] if body.kind == "app" else []
            if self.step(body, env) != "simp" or len(inner) != 2 or inner[0].kind != "name" or inner[0].text != e:
                return None
            if mentions(inner[1], e):
                return None
            arms.append((pattern, inner[1], line))
        return Node("elim", x.line, value=args[0], arms=arms)

    def e_app(self, x, env, want):
        found = self.matched(x, env)
        return self.e_elim(found, env, want) if found else super().e_app(x, env, want)

    def e_elim(self, x, env, want):
        if not x.arms:
            return self.ground(self.facts(x.value, env), env, node=x)
        return super().e_elim(x, env, want)

    def e_record(self, x, env, want):
        if x.base is None and {n for n, _, _ in x.fields} == {"val", "isLt"}:
            self.imports.add("x86::Std::Fin")
            return f"Fin({', '.join(f'{n} = {self.expr(v, env)}' for n, v, _ in x.fields)})"
        try:
            return super().e_record(x, env, want)
        except Unsupported as e:
            if "records have the fields" not in str(e):
                raise
        # Heather knows which one it expects.
        return f"_({', '.join(f'{ident(n)} = {self.expr(v, env)}' for n, v, _ in x.fields)})"

    def e_unfold(self, x, env, want):
        return self.within(x, lambda: self.expr(x.body, env, want))

    def e_lambda(self, x, env, want):
        if not is_path(x):
            return super().e_lambda(x, env, want)
        env, out = dict(env), []
        binders = [(n, t) for ns, t in x.binders for n in ns][:-1]
        for n, t in binders:
            shown = f": {self.expr(t, env)}" if t else ""
            out.append((self.bind(n, env) if n != "_" else "_") + shown)
        proof = self.ground(self.along(x, env), env, node=x)
        return f"|{', '.join(out)}| {proof}" if out else proof

    def solved(self, a, args):
        """The implicit arguments of a call that its explicit ones settle."""
        params = [p for p in self.pieces(a.type, [])[0]]
        names = {n for n, _, m in params if m == "implicit"}
        out = {}
        def fit(t, u):
            if u is None or t.kind == "name" and t.text in names:
                if u is not None and all(self.in_scope(y) for y in nodes(u) if y.kind == "name"):
                    out.setdefault(t.text, u)
            elif t.kind == u.kind == "app" and len(t.args) == len(u.args):
                fit(t.head, u.head)
                for (_, _, x), (_, _, y) in zip(t.args, u.args):
                    fit(x, y)
            elif t.kind == u.kind == "infix" and t.op == u.op:
                fit(t.left, u.left)
                fit(t.right, u.right)
        for (_, t, _), x in zip([p for p in params if p[2] == "explicit"], [x for m, _, x in args if m == "explicit"]):
            fit(t, self.type_of(x))
        # The clause may name them differently.
        bound = [p.text for m, _, p in a.clauses[0][0] if m == "implicit" and p.kind == "name"]
        return {b: out[n] for b, (n, _, _) in zip(bound, [p for p in params if p[2] == "implicit"]) if n in out}

    def reference(self, d, env, node):
        """A constructor of another module's type can have the same path."""
        out = super().reference(d, env, node)
        if d.module != self.module and d.kind != "data" and out.count("::") == 1:
            owner, name = out.split("::")
            if self.world.constructors(self).get((owner, name), {d.module}) - {d.module}:
                return "x86::" + "::".join(d.module.split(".")[1:]) + "::" + out
        return out

    def constructor_owner(self, d, c, env, node):
        """Proofs see everything, so also functions named after a constructor."""
        owner = self.reference(d, env, node)
        if self.world.functions(self).get((owner, self.constructor_name(d, c)), {d.module}) - {d.module}:
            return "x86::" + "::".join(d.module.split(".")[1:]) + "::" + owner
        return owner

    def outside(self, path, name, node):
        out = super().outside(path, name, node)
        if out.startswith("Native::"):
            self.imports.add(LIBRARY)
        return out

    def in_scope(self, x):
        try:
            return x.text.split(".")[0] in self.typing or bool(self.meanings(x.text, x))
        except Unsupported:
            return False

    def unfolded(self, t):
        if t.kind == "prefix" and t.op == "¬":
            return Node("infix", t.line, op="→", left=t.arg, right=Node("name", t.line, text="Void"))
        if t.kind == "let" and not isinstance(t.name, Node):
            return self.replaced(t.body, {t.name: t.value}, getattr(t, "module", None) or self.module)
        head, args = (t.head, t.args) if t.kind == "app" else (t, [])
        if head.kind == "name" and (found := self.meanings(head.text, t)) and found[0][0][0] == "decl":
            a = found[0][0][1]
            if a.kind == "def" and self.is_type(a.type) and len(a.clauses) == 1 and any(m != "explicit" for m, _, _ in a.clauses[0][0]):
                given, names = iter([x for m, _, x in args if m == "explicit"]), {}
                known = self.solved(a, args)
                for m, _, p in a.clauses[0][0]:
                    x = next(given, None) if m == "explicit" else known.get(p.text) or Node("name", t.line, text="_")
                    if x is None or p.kind != "name":
                        return t
                    names[p.text] = x
                return self.replaced(a.clauses[0][1], names, a.module)
        return super().unfolded(t)

    # --- declarations

    @staticmethod
    def parameters(values):
        """Upstream's tests for equality come with their laws, ours apart."""
        out = []
        for name, type in values:
            out.append((name, type))
            if isinstance(name, str) and name.startswith("inst ") and type.startswith("DecidableEq<"):
                out.append((name + "_law", type.replace("DecidableEq", "LawfulEq", 1)))
        return Emitter.parameters(out)

    @staticmethod
    def claim_heading(name, types, values, out):
        return MARKS[0] + Emitter.claim_heading(name, types, values, out) + MARKS[1]

    def heading(self, name, types, values, out):
        if self.proving:
            return self.claim_heading(name, types, self.parameters(values), out)
        return super().heading(name, types, values, out)

    hand = by_hand()

    def function(self, d, name):
        # A local function only has the name that we give it.
        text = self.hand.get(f"{d.module}.{d.name if '-' in d.name or f'{d.module}.{d.name}' in self.hand else name}")
        if text is not None:
            for m in re.findall(r"^import (.*);$", text, re.M):
                self.imports.add(m)
            text = re.sub(r"^import .*;\n", "", text, flags=re.M).strip()
            if not re.search("(?m)^[^/]", text):
                return ""
        body = text
        old = self.opened, getattr(self, "proving", False)
        self.proving = self.is_claim(d.type, d.module)
        self.opened = [d, *old[0]]
        self.untuple(d)
        typing = self.typing, self.most
        self.scan(d)
        try:
            text = super().function(d, name)
            if body is not None and not body.startswith("{"):
                # Translating the original has added the imports of its statement.
                return "\n\n".join(map(marked, declarations(f"// {heather.OURS}\n{body}")))
            text = text.removeprefix(MARKS[0])
            if body is not None:
                text = f"// {heather.OURS}\n" + text[:text.index(MARKS[1]) + 1] + " " + body
            text = MARKS[0] + text + MARKS[2]
            if f"{d.module}.{d.name}" in SPLIT:
                self.imports.add("x86::Proofs::Members")
                text = by_line(name, text)
            return text
        finally:
            self.opened, self.proving = old
            self.typing, self.most = typing

    def untuple(self, d):
        """Name a tuple in a clause and take it apart inside."""
        for k, (given, body, where, line) in enumerate(d.clauses):
            row = []
            for i, (mode, name, x) in enumerate(given):
                if x.kind == "tuple" and all(y.kind == "tuple" or y.kind == "name" and (y.text == "_" or self.constructor(y.text, y) is None)
                                             for y in nodes(x.items)):
                    v = Node("name", x.line, text=f"pair{i}")
                    body = Node("let", line, name=x, type=None, value=v, body=body)
                    x = v
                row.append((mode, name, x))
            d.clauses[k] = (row, body, where, line)

    # --- laws of equality

    def equality(self, d):
        """A type of the proofs has the laws next to its test."""
        helpers, instance = super().equality(d)
        if instance is None:
            return helpers, instance
        laws, law = self.laws(d)
        return [*helpers, (None, instance), *[(None, MARKS[0] + x + MARKS[2]) for x in laws]], law

    def laws(self, d):
        """That the test for equality decides it, for a type of upstream's."""
        type = d.type
        while type.kind == "pi":
            type = type.result
        type = type.args[0][2]
        head = type.head if type.kind == "app" else type
        found = self.world.meanings(d.module, head.text)[0][0]
        if found[0] != "decl":
            return [], None
        t = found[1]
        self.imports |= {LAWS, heather.BASIC}
        self.reach(t)
        self.reach(d)
        full = self.reference(t, {}, d)
        name = full.replace("::", "_")
        types, values = [], []
        for b, kind in zip([b for b in t.params for _ in b.names], self.parameter_kinds(t)):
            (types if kind == "<" else values).append(b)
        tn = [n for b in t.params if b in types for n in b.names]
        vn = [(n, b) for b in t.params if b in values for n in b.names]
        space = full
        full += (f"<{', '.join(tn)}>" if tn else "") + (f"({', '.join(n for n, _ in vn)})" if vn else "")
        given = [x for n in tn for x in (f"inst d{n}: DecidableEq<{n}>", f"inst l{n}: LawfulEq<{n}>")]
        given += [f"{{ {n}: {self.expr(b.type, {})} }}" for n, b in vn]
        gen = f"<{', '.join(tn)}>" if tn else ""
        over = gen + (f"({', '.join(given)})" if given else "")
        most = "".join(x + ", " for x in given)
        out = []
        theorem = lambda n, ps, claim, body: out.append(f"theorem {name}_{n}{gen}({most}{ps}): {claim}{MARKS[1]} {body}")
        members = [(c, type) for names, type, _ in t.members for c in names] if t.kind == "data" else []
        if members and all(type.kind == "name" for _, type in members):
            all_of = ", ".join(f"{space}::{self.constructor_name(t, c)}" for c, _ in members)
            first = f"{space}::{self.constructor_name(t, members[0][0])}"
            rows = ",\n".join(f"{self.constructor_name(t, c)} => Refl()" for c, _ in members)
            self.imports |= {"x86::Std::List", "x86::Std::Nat", "x86::Std::Option"}
            out.append(f"fn {name}_at(n: Nat) → {full} {{ Option::getD(List::get_opt([{all_of}], n), {first}) }}")
            theorem("back", f"x: {full}", f"{name}_at({space}::position(x)) == x", f"{{\nmatch x {{\n{rows}\n}}\n}}")
            theorem("sound", f"a, b: {full}, h: beq(a, b) == true", "a == b",
                    f"{{ by ground({name}_back(a), {name}_back(b), same_sound({space}::position(a), {space}::position(b), h)) }}")
            theorem("same", f"a: {full}", "beq(a, a) == true", f"{{ same_refl({space}::position(a)) }}")
        else:
            theorem("sound", f"a, b: {full}, h: beq(a, b) == true", "a == b", f"{{ by ground({space}::same) }}")
            theorem("same", f"a: {full}", "beq(a, a) == true", f"{{ by ground({space}::same) }}")
        over = over + " " if over else " "
        return out, f"instance{over}LawfulEq<{full}> {{ sound := {name}_sound, same := {name}_same }}"


def is_claimed(p, d):
    return p.is_claim(d.type, d.module)

def equality_file(world, closure, commit):
    """The laws of all the types that the definitions compare."""
    order, seen = [], set()
    def visit(m):
        if m in seen or m not in closure.need:
            return
        seen.add(m)
        paths = {p for targets in world.source(m).scope.values() for p, _ in targets}
        for n in sorted(paths | {p.rpartition(".")[0] for p in paths}):
            visit(n)
        order.append(m)
    for m in sorted(closure.need):
        visit(m)
    out, imports = [], set()
    for m in order:
        if is_proof_module(m) or m in heather.BY_HAND:
            continue
        emitter = Prover(world, closure, m)
        for d in closure.need[m]:
            if heather.is_discrete(d):
                laws, law = emitter.laws(d)
                out += [MARKS[0] + x + MARKS[2] + "\n" for x in laws] + ([law + "\n"] if law else [])
                emitter.imports.add("x86::" + "::".join(m.split(".")[1:]))
        imports |= emitter.imports
    return "\n".join(["// The tests for equality that the x86 model uses decide equality.", "// Written by scripts/rattle-import. Change the script, not this file.",
                      *(f"import {m};" for m in sorted(imports)), "", *out])
