#!/usr/bin/env python3
"""Import a C integer function or byte-writing procedure. See README.md for the trust boundary."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass

from clang_index import Index
from compile_commands import Compilation, DIALECTS, Unsupported, profile
from contracts import CONTRACTS, INFER_FOLD, INFER_PATHS, ORDERS, Fold, environment, proof_mode, types_for, verification
from obstacles import Attempts, Obstacle, explain, refuse
from shapes import features
from typedefs import Declarations

TARGETS = {"linux": "x86_64-pc-linux-gnu", "windows": "x86_64-pc-windows-msvc",
           "mingw": "x86_64-w64-windows-gnu"}
OPS = {"+": "add", "-": "sub", "*": "mul", "/": "quot", "^": "xor", "|": "bor"}


def span(node):
    """Half-open byte interval in the exact input to the parser."""
    r = node["range"]
    return [r["begin"]["offset"], r["end"]["offset"] + r["end"]["tokLen"]]


def children(node, count):
    items = node.get("inner", [])
    if len(items) != count:
        refuse(node, f"expected {count} children, found {len(items)}")
    return items


def spelling(ty):
    return ty.get("desugaredQualType", ty["qualType"])


@dataclass(frozen=True)
class Call:
    """Only the reader builds these applications. No C expression text is spliced in."""
    head: str
    args: tuple

    def __str__(self):
        return f"{self.head}({', '.join(map(str, self.args))})"

    def render(self, indent):
        compact = str(self)
        if indent + len(compact) <= 112:
            return compact
        pad = " " * indent
        parts = [a.render(indent + 4) if isinstance(a, Call) else str(a) for a in self.args]
        return self.head + "(\n" + "".join(f"{pad}    {a},\n" for a in parts) + pad + ")"

    def closed(self):
        # Give the user an early error. Heather rechecks this on the actual body.
        if self.head == "Statement::seq":
            return self.args[1].closed()
        if self.head == "Statement::choose":
            return self.args[1].closed() and self.args[2].closed()
        return self.head == "Statement::ret"


def slot(i):
    return Call("HList::In::of_get", (i,))


@dataclass(frozen=True)
class Parameter:
    width: int
    pointer: bool
    const: bool
    restrict: bool

    def formal(self, node):
        if not self.pointer:
            return f"Store::Formal::word({self.width})"
        if self.width != 8:
            refuse(node, "expected a byte pointer")
        return f"Store::Formal::pointer({str(self.const).lower()}, {str(self.restrict).lower()})"


@dataclass(frozen=True)
class Word:
    width: int
    term: Call

    def convert(self, width):
        if self.width == width:
            return self
        return Word(width, Call("Expr::convert", (self.width, width, self.term)))


@dataclass(frozen=True)
class Invocation:
    width: int
    prototype: str
    index: int
    inputs: Call


def arguments(items):
    return Call("", (*items, "()")) if items else Call("", ())


def numeral(n):
    """A large value stays in digits when checking a source certificate."""
    if n < 256:
        return str(n)
    return f"Numeral::value(16, {[int(d, 16) for d in format(n, 'x')]})"


def literal(w, n, *, digits=False):
    # A cast of -1 is a common limit. Keep its value at the width of the
    # destination, so a graph comparison never expands 2^64 - 1 as a numeral.
    if digits and n >= 256:
        value = Call("BitVec::of_nat", (numeral(n),))
    else:
        value = "BitVec::all_ones" if n == (1 << w) - 1 else n
    return Word(w, Call("Expr::literal", (w, value)))


def binary(node, w, op, a, b, signed=False):
    if op == "<<" and w == a.width:
        return Word(w, Call("Expr::shift_left", (w, b.width, str(signed).lower(), a.term, b.term)))
    if op == ">>" and w == a.width:
        # C promotes each operand separately. There is no common width here.
        return Word(w, Call("Expr::shift_right", (w, b.width, a.term, b.term)))
    if w != a.width or w != b.width or op not in OPS:
        refuse(node, f"unsupported operation or conversions for {op}")
    return Word(w, Call("Expr::binary", (w, "Op::" + OPS[op], a.term, b.term)))


class Reader:
    """Index the declarations, ABI and Clang type choices once per translation unit."""

    def __init__(self, tree, target, *, type_source=None, digits=False):
        self.target = target
        self.digits = digits
        long = 64 if target == "linux" else 32
        self.widths = {"unsigned char": 8, "unsigned short": 16, "unsigned int": 32,
                       "unsigned long": long, "unsigned long long": 64}
        self.signed = {"int": 32, "long": long, "long long": 64}
        self.decls = tree if isinstance(tree, Index) else tree["inner"]
        self.popcount = set()
        self.typedefs = []
        self.definitions = []
        # Clang prints the function result and pointer pointee as text, sometimes
        # retaining typedefs. Use only names resolved to known unsigned types.
        self.by_name = {}
        self.position = {}
        for pos, d in enumerate(self.decls):
            if d["kind"] == "FunctionDecl":
                self.position[d["id"]] = pos
                if (d.get("isImplicit") and d.get("name") == "__builtin_popcountll"
                        and spelling(d["type"]) == "int (unsigned long long)"
                        and any(a["kind"] == "BuiltinAttr" for a in d.get("inner", []))):
                    self.popcount.add(d["id"])
                if any(n["kind"] == "CompoundStmt" for n in d.get("inner", [])):
                    self.by_name.setdefault(d["name"], []).append(pos)
                    if "includedFrom" not in d.get("loc", {}):
                        self.definitions.append(pos)
            if d["kind"] == "TypedefDecl":
                ty = spelling(d["type"])
                if ty in self.widths:
                    self.widths[d["name"]] = self.widths[ty]
                    self.typedefs.append(d)
        self.headers = Declarations(self, type_source) if type_source is not None else None

    def width(self, node, ty=None):
        ty = spelling(node["type"]) if ty is None else ty
        if ty not in self.widths:
            refuse(node, f"expected an unsigned integer, found {ty!r}")
        return self.widths[ty]

    def parameter(self, p, memory):
        if p["kind"] != "ParmVarDecl" or p.get("inner") or not p.get("name"):
            refuse(p, "expected a named unannotated parameter")
        # Clang adjusts array declarators to pointer types. An array
        # parameter can carry bounds, effects or a static requirement.
        loc, end = p["loc"], p["range"]["end"]
        if loc.get("spellingLoc", loc)["offset"] != end.get("spellingLoc", end)["offset"]:
            refuse(p, "expected the parameter name last (no array declarator)")
        ty = spelling(p["type"])
        ptr = re.fullmatch(r"(const )?(.+) \*(restrict)?", ty)
        if ptr and not memory and (not ptr[1] or ptr[3]):
            refuse(p, f"expected an unsigned integer, found {ty!r}")
        w = self.width(p, ptr[2] if ptr else ty)
        return Parameter(w, bool(ptr), bool(ptr and ptr[1]), bool(ptr and ptr[3]))

    def select(self, name):
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name):
            raise Unsupported("expected an ASCII C function name")
        definitions = self.by_name.get(name, ())
        if len(definitions) != 1:
            raise Unsupported(f"expected one definition of {name}, found {len(definitions)}")
        return self.decls[definitions[0]]

    def declarations(self, fn):
        """Follow this definition's previous declarations, never later prototypes."""
        seen = {fn["id"]}
        position = self.position[fn["id"]]
        while (previous := fn.get("previousDecl")) in self.position:
            earlier = self.position[previous]
            if earlier >= position:
                refuse(fn, "inconsistent previous declaration")
            seen.add(previous)
            position, fn = earlier, self.decls[earlier]
        return seen

    def function(self, name, receipt=None, resolve=None, alias=None):
        return Body(self).function(name, receipt, resolve, alias)

    def procedure(self, name, receipt):
        return Body(self).procedure(name, receipt)

    def program(self, name, receipt=None, aliases=None):
        """Import a closed acyclic call graph in dependency order."""
        done, active, functions, details = {}, set(), {}, {}

        def visit(key):
            if key in active:
                raise Unsupported(f"recursive call to {key}")
            if key not in done:
                active.add(key)
                f = Body(self)
                detail = {} if receipt is not None else None
                functions[key] = f.function(key, detail, visit, (aliases or {}).get(key))
                details[key] = detail
                done[key] = f
                active.remove(key)
            return done[key]

        visit(name)
        if receipt is not None:
            receipt.update(details.pop(name))
            receipt["dependencies"] = details
        return functions

    def inventory(self, expanded=None):
        """List scalar graphs and, when bytes are available, memory candidates."""
        rows = []
        for pos in self.definitions:
            d = self.decls[pos]
            body = next(n for n in d["inner"] if n["kind"] == "CompoundStmt")
            name = d["name"]
            row = {"function": name, "definition": span(d), "features": features(body)}
            try:
                bodies = self.program(name)
                row["dependencies"] = list(bodies)[:-1]
                row["graph_sha256"] = sha256(module(bodies.values()).encode())
            except Unsupported as e:
                row["outside"] = str(e)
                if expanded is not None:
                    try:
                        text, detail = self.memory(name, expanded)
                        row["mode"] = detail["mode"]
                        row["module_sha256"] = sha256(text.encode())
                    except Unsupported as refused:
                        row["memory_obstacles"] = str(refused)
            rows.append(row)
        return rows

    def memory(self, name, expanded, mode=None, contract=None):
        """Try independent readers. Never combine partial translations from failed attempts."""
        refusals = []
        for kind, generate in (("procedure", procedure_module), ("driver", driver_module)):
            if mode and mode != kind:
                continue
            detail = {"mode": kind}
            try:
                request = (contract, self.target, detail) if contract else None
                return generate(self, name, expanded, detail, request), detail
            except Unsupported as e:
                refusals.append((kind, Obstacle.snapshot(e)))
        raise Attempts(refusals)


class Body:
    """Bindings, local types and calls belong to a single translation attempt."""

    def __init__(self, unit):
        self.unit = unit

    def reference(self, node):
        if node["kind"] != "DeclRefExpr":
            refuse(node, "expected a direct variable reference")
        key = node["referencedDecl"]["id"]
        if key not in self.bindings:
            refuse(node, "global, unbound or self-initializing variable")
        return self.bindings[key]

    def bind(self, node, kind, w, i):
        self.bindings[node["id"]] = (kind, w, i)
        if self.slots is not None:
            self.slots.append({"name": node["name"], "kind": kind, "index": i, "bits": w,
                               "declaration": span(node)})

    def subscript(self, node):
        ptr, index = children(node, 2)
        if ptr.get("castKind") != "LValueToRValue":
            refuse(ptr, "expected a pointer parameter")
        source, w, i = self.reference(*children(ptr, 1))
        ty = spelling(node["type"])
        if source != "array" or self.unit.width(node, ty.removeprefix("const ")) != w:
            refuse(node, "inconsistent array element type")
        return w, i, self.expr(index)

    def expr(self, node):
        kind = node["kind"]
        ty = spelling(node["type"])
        if kind == "ParenExpr":
            return self.expr(*children(node, 1))
        if kind == "IntegerLiteral":
            n = int(node["value"])
            w = self.unit.signed[ty] if ty in self.unit.signed else self.unit.width(node)
            if not 0 <= n < 1 << (w - (ty in self.unit.signed)):
                refuse(node, "literal outside the nonnegative range")
            return literal(w, n, digits=self.unit.digits)
        if kind in ("ImplicitCastExpr", "CStyleCastExpr"):
            child, = children(node, 1)
            cast = node["castKind"]
            # The magnitude is representable, so signed negation is defined.
            # The conversion to unsigned reduces the negative value modulo 2^w.
            if (cast == "IntegralCast" and child["kind"] == "UnaryOperator"
                    and child["opcode"] == "-" and spelling(child["type"]) in self.unit.signed):
                arg, = children(child, 1)
                if arg["kind"] != "IntegerLiteral" or spelling(arg["type"]) != spelling(child["type"]):
                    refuse(child, "expected the negation of a signed integer literal")
                self.expr(arg)  # checks the literal's signed range
                w = self.unit.width(node)
                return literal(w, -int(arg["value"]) % (1 << w))
            x = self.expr(child)
            if cast == "LValueToRValue":
                if x.width != self.unit.width(node):
                    refuse(node, "unexpected conversion on read")
                return x
            if cast in ("IntegralCast", "NoOp"):
                # Magnitudes of promoted bytes/shorts fit in signed int. We
                # still refuse all other signed casts.
                if ty == "int" and x.width < 32:
                    return x.convert(32)
                return x.convert(self.unit.width(node))
            refuse(node, f"cast {cast}")
        if kind == "DeclRefExpr":
            source, w, i = self.reference(node)
            if source == "array":
                refuse(node, "array pointer outside a subscript")
            return Word(w, Call("Expr::" + source, (w, slot(i))))
        if kind == "ArraySubscriptExpr":
            w, i, j = self.subscript(node)
            return Word(w, Call("Expr::load", (w, j.width, slot(i), j.term)))
        if kind == "CallExpr":
            if not node.get("inner") or node["inner"][0].get("castKind") != "BuiltinFnToFnPtr":
                refuse(node, "a call in an expression needs a model for the callee and its effects")
            fn, arg = children(node, 2)
            if ty != "int" or spelling(arg["type"]) != "unsigned long long":
                refuse(node, "unsupported builtin signature")
            ref, = children(fn, 1)
            if ref["kind"] != "DeclRefExpr" or ref["referencedDecl"]["id"] not in self.unit.popcount:
                refuse(node, "expected the compiler's __builtin_popcountll")
            x = self.expr(arg)
            if x.width != 64:
                refuse(arg, "missing argument conversion for __builtin_popcountll")
            return Word(32, Call("Expr::popcountll", (x.term,)))
        if kind == "BinaryOperator":
            a, b = children(node, 2)
            op = node["opcode"]
            signed = op in ("<<", "|") and ty in self.unit.signed
            w = self.unit.signed[ty] if signed else self.unit.width(node)
            return binary(node, w, op, self.expr(a), self.expr(b), signed)
        refuse(node, "expected a side-effect-free integer expression")

    def test(self, node):
        if node["kind"] == "ParenExpr":
            return self.test(*children(node, 1))
        if node["kind"] != "BinaryOperator":
            refuse(node, "expected a comparison or short-circuit test")
        op = node["opcode"]
        left, right = children(node, 2)
        if op in ("&&", "||"):
            how = "both" if op == "&&" else "either"
            return Call("Test::" + how, (self.test(left), self.test(right)))
        a, b = self.expr(left), self.expr(right)
        tests = {"<": "less", ">=": "less", ">": "greater", "<=": "greater", "==": "equal", "!=": "equal"}
        if op not in tests or a.width != b.width:
            refuse(node, f"unsupported comparison or conversions for {op}")
        term = Call("Test::" + tests[op], (a.width, a.term, b.term))
        return Call("Test::neg", (term,)) if op in ("!=", "<=", ">=") else term

    def rhs(self, node):
        """Keep calls as separate steps. No hidden calls in the argument expressions."""
        if node["kind"] != "CallExpr" or node["inner"][0].get("castKind") == "BuiltinFnToFnPtr":
            return self.expr(node)
        fn, *actuals = node["inner"]
        if self.resolve is None or fn.get("castKind") != "FunctionToPointerDecay":
            refuse(fn, "expected a direct call in a linked program")
        ref, = children(fn, 1)
        decl = ref.get("referencedDecl", {})
        if ref["kind"] != "DeclRefExpr" or decl.get("kind") != "FunctionDecl":
            refuse(fn, "indirect call")
        name = decl["name"]
        try:
            callee = self.resolve(name)
        except Unsupported as error:
            raise Obstacle.through(ref, name, error) from None
        if decl["id"] not in callee.declarations or len(actuals) != len(callee.params):
            refuse(node, f"unresolved declaration or argument count for {name}")
        inputs = []
        for value, (kind, width) in zip(actuals, callee.params):
            if kind == "word":
                x = self.expr(value)
                if x.width != width:
                    refuse(value, "missing conversion before call")
                inputs.append(x.term)
            else:
                if value.get("castKind") != "LValueToRValue":
                    refuse(value, "expected an unchanged array argument")
                source, w, i = self.reference(*children(value, 1))
                if source != "array" or w != width:
                    refuse(value, "incompatible array argument")
                inputs.append(slot(i))
        if self.unit.width(node) != callee.result:
            refuse(node, "incompatible function result")
        self.imports[name] = callee
        return Invocation(callee.result, callee.prototype, list(self.imports).index(name), arguments(inputs))

    def assignment(self, node):
        kind = node["kind"]
        if kind == "VarDecl":
            if "storageClass" in node or "tls" in node or "init" not in node:
                refuse(node, "expected an initialized automatic local")
            w = self.unit.width(node)
            x = self.rhs(*children(node, 1))
            i = len(self.locals)
            self.locals.append(w)
            self.bind(node, "local", w, i)
            return w, i, x
        op = node.get("opcode")
        if (kind, op) not in (("BinaryOperator", "="), ("UnaryOperator", "++"),
                              ("CompoundAssignOperator", "+=")):
            refuse(node, f"unsupported statement {op or kind}")
        items = children(node, 1 if op == "++" else 2)
        dest = items[0]
        source, w, i = self.reference(dest)
        if source != "local":
            refuse(dest, "only local variables may change")
        if op == "=":
            return w, i, self.rhs(items[1])
        if op == "++":
            # The result of ++ is discarded. The stored value wraps at w bits.
            return w, i, binary(node, w, "+", self.expr(dest), literal(w, 1))
        calc = self.unit.width(node, spelling(node["computeResultType"]))
        x = binary(node, calc, "+", self.expr(dest).convert(calc), self.expr(items[1]))
        return w, i, x.convert(w)

    def returning(self, node):
        if node["kind"] == "ConditionalOperator":
            cond, yes, no = children(node, 3)
            return Call("Statement::choose", (self.test(cond), self.returning(yes), self.returning(no)))
        x = self.expr(node)
        if x.width != self.result:
            refuse(node, "missing return conversion")
        return Call("Statement::ret", (x.term,))

    def statement(self, node):
        """Emit a tree, with no jump targets. Heather gives it control flow."""
        def command(op, *args):
            return Call(("Store::Action::" if self.void else "Statement::") + op, args)

        kind = node["kind"]
        if kind in ("CompoundStmt", "DeclStmt"):
            if not node.get("inner"):
                refuse(node, "empty block")
            first, *rest = node["inner"]
            tree = self.statement(first)
            for stmt in rest:
                tree = command("seq", tree, self.statement(stmt))
            return tree
        if kind == "ReturnStmt":
            if self.void:
                refuse(node, "expected fall-through from a procedure")
            return self.returning(*children(node, 1))
        if kind == "IfStmt":
            cond, yes, *other = children(node, 3 if node.get("hasElse") else 2)
            args = self.test(cond), self.statement(yes)
            if not other:
                if self.void:
                    refuse(node, "expected both branches in a procedure")
                return command("when", *args)
            return command("choose", *args, self.statement(other[0]))
        if kind == "WhileStmt":
            cond, body = children(node, 2)
            return command("loop", self.test(cond), self.statement(body))
        if kind == "ForStmt":
            init, var, cond, inc, body = children(node, 5)
            if var or not init or not cond or not inc:
                refuse(node, "expected a complete for loop")
            # Neither continue nor break is in the fragment.
            before = self.statement(init)
            test = self.test(cond)
            turn = command("seq", self.statement(body), self.statement(inc))
            return command("seq", before, command("loop", test, turn))
        if self.void and kind == "BinaryOperator" and node.get("opcode") == "=":
            dest, source = children(node, 2)
            if dest["kind"] == "ArraySubscriptExpr":
                w, i, j = self.subscript(dest)
                value = self.expr(source)
                if w != 8 or i not in self.writable or w != value.width:
                    refuse(node, "expected a byte assignment through a writable pointer")
                return command("write", j.width, slot(i), j.term, value.term)
        w, i, x = self.assignment(node)
        if w != x.width:
            refuse(node, "missing assignment conversion")
        if isinstance(x, Invocation):
            site = Call("Site::mk", (x.prototype, slot(x.index), x.inputs, slot(i)))
            return Call("Statement::invoke", (site,))
        return command("set", w, slot(i), x.term)

    def definition(self, name, receipt, resolve, void):
        fn = self.unit.select(name)
        self.resolve = resolve
        self.void = void
        self.imports = {}
        self.declarations = self.unit.declarations(fn)
        self.bindings = {}
        self.slots = [] if receipt is not None else None
        self.locals = []
        if fn.get("variadic"):
            refuse(fn, "variadic function")
        result = spelling(fn["type"]).split(" (", 1)[0]
        if void and result != "void":
            refuse(fn, "expected a void procedure")
        self.result = None if void else self.unit.width(fn, result)
        self.params = []
        self.writable = set()
        self.formals = []
        # Visibility and DLL exports affect linking. Keep their spelling
        # ranges for callers that need to check symbol resolution. Neither
        # changes computation inside the selected definition.
        items = fn["inner"]
        export = self.unit.target in ("mingw", "windows") and items[-1]["kind"] == "DLLExportAttr"
        visibility = self.unit.target == "linux" and items[-1]["kind"] == "VisibilityAttr"
        *decls, body = items[:-1] if export or visibility else items
        if body["kind"] != "CompoundStmt":
            refuse(body, "expected an unannotated function body")
        for i, p in enumerate(decls):
            param = self.unit.parameter(p, void)
            if void:
                self.formals.append(param.formal(p))
                if param.pointer and not param.const:
                    self.writable.add(i)
            self.params.append(("array" if param.pointer else "word", param.width))
            self.bind(p, "array" if param.pointer else "param", param.width, i)
        stmt = self.statement(body)
        if receipt is not None:
            receipt.update({"function": name, "definition": span(fn), "slots": self.slots,
                            "imports": list(self.imports),
                            "result_bits": self.result, "symbol": fn.get("mangledName"),
                            "storage": fn.get("storageClass"),
                            "visibility": span(items[-1]) if visibility else None,
                            "dllexport": span(items[-1]) if export else None})
            if fn.get("inline"):
                receipt["inline"] = True
        return body, stmt

    def procedure(self, name, receipt):
        body, stmt = self.definition(name, receipt, None, True)
        slots = self.slots
        if any(not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", s["name"]) for s in slots):
            refuse(body, "expected ASCII variable names")
        if len({s["name"] for s in slots}) != len(slots):
            refuse(body, "shadowing is outside the procedure reader")
        params = ", ".join(f'(b"{s["name"]}", {f})'
                           for s, f in zip(slots, self.formals))
        locals_ = ", ".join(f'(b"{s["name"]}", {s["bits"]})' for s in slots if s["kind"] == "local")
        header = f"Store::Header::mk([{params}], [{locals_}])"
        static = "true" if receipt["storage"] == "static" else "false"
        proc = Call("Store::Procedure::mk", (static, header, stmt))
        return f"    fn Imported::{name} → Store::Procedure {{\n        {proc.render(8)}\n    }}"

    def function(self, name, receipt=None, resolve=None, alias=None):
        body, stmt = self.definition(name, receipt, resolve, False)
        if not stmt.closed():
            refuse(body, "control may fall through the end")
        params = "[" + ", ".join(f"Param::{k}({w})" for k, w in self.params) + "]"
        self.prototype = f'Prototype::mk(b"{name}", {params}, {self.result})'
        imports = "[" + ", ".join(f.prototype for f in self.imports.values()) + "]"
        sig = f"Signature::mk({params}, {self.locals}, {self.result}, {imports})"
        term = Call("Function::of_body", (sig, stmt))
        ident = alias or name
        body = f"    fn Imported::{ident} → Function {{\n        {term.render(8)}\n    }}"
        self.provider = f'Imported::{ident}.provide(b"{name}")'
        if self.imports:
            links = arguments([f.provider for f in self.imports.values()])
            supplied = Call(f"Imported::{ident}.linked_service", (links, f'b"{name}"'))
            self.provider = "Exported::" + ident
            body += (f'\n\n    fn {self.provider} → Service(Imported::{ident}.prototype(b"{name}")) {{\n'
                     f'        {supplied.render(8)}\n    }}')
        return body


def clang_command(target, std):
    flags = ["-ffreestanding"] if target == "windows" else []
    return [os.environ.get("CLANG", "clang"), "--target=" + TARGETS[target], "-std=" + std, *flags]


def invoke(cmd, data=None, cwd=None, *, diagnostics=None, output=subprocess.PIPE):
    p = subprocess.run(cmd, input=data, cwd=cwd, stdout=output, stderr=subprocess.PIPE, timeout=90)
    if diagnostics is not None:
        diagnostics["parse_diagnostics"] = p.stderr.decode(errors="replace")
    if p.returncode:
        raise Unsupported(p.stderr.decode(errors="replace").strip() or f"{cmd[0]} exited {p.returncode}")
    return p.stdout


def preprocess(path, target, std, flags, receipt, build):
    """Keep the precise input even when the host parser cannot read the whole file."""
    driver = clang_command(target, std)
    source = path.read_bytes()
    if build:
        cpp = build.cpp
        expanded = invoke(cpp, cwd=build.directory)
        driver.extend(build.language_flags)
    elif path.suffix == ".i":
        if flags:
            raise Unsupported("the .i input has already been preprocessed")
        cpp = None
        expanded = source
    else:
        cpp = [*driver, "-Werror", *flags, "-E", "-x", "c", "--", str(path.resolve())]
        expanded = invoke(cpp)
    if receipt is not None:
        receipt.update({"source": str(path.resolve()), "source_sha256": sha256(source),
                        "target": TARGETS[target], "std": std, "directory": str(Path.cwd()),
                        "preprocess": cpp, "input_sha256": sha256(expanded)})
        if build:
            receipt["build"] = {"entry": build.entry, "directory": str(build.directory),
                                "arguments": build.argv, "probe": build.probe,
                                "version": invoke([cpp[0], "--version"]).decode().splitlines()[0]}
    return driver, expanded


def frontend_args(driver, *, dump=True, warnings=("-Werror", "-Wuninitialized", "-Wvla")):
    extra = ["-Xclang", "-ast-dump=json"] if dump else []
    return [*driver, *warnings, *extra, "-fsyntax-only", "-x", "cpp-output", "-"]


def translation_unit(path, target="linux", std="c17", flags=(), receipt=None, save_input=None, build=None,
                     *, build_warnings=False, dump=None):
    driver, expanded = preprocess(path, target, std, flags, receipt, build)
    if build_warnings and (build is None or receipt is None):
        raise Unsupported("using build warnings requires a compilation entry and a receipt")
    if build and build.cl:
        if target != "windows":
            raise Unsupported("expected clang-cl for the Windows x64 MSVC target")
        frontend = build.cl.frontend(build.cpp[0], build_warnings)
    elif build_warnings:
        warnings = [a for a in build.cpp if a.startswith(("-W", "-pedantic"))]
        frontend = frontend_args(driver, warnings=warnings)
    else:
        frontend = frontend_args(driver)
    cwd = build.directory if build and build.cl else Path.cwd()
    if receipt is not None:
        receipt.update({"clang_version": invoke([frontend[0], "--version"]).decode().splitlines()[0],
                        "parse": frontend, "parse_directory": str(cwd)})
    diagnostics = receipt if build_warnings else None
    if dump is None:
        tree = json.loads(invoke(frontend, expanded, cwd=cwd, diagnostics=diagnostics))
    else:
        invoke(frontend, expanded, cwd=cwd, diagnostics=diagnostics, output=dump)
        if receipt is not None:
            receipt["dump_bytes"] = dump.tell()
        tree = Index(dump)
    if save_input:
        save_input.write_bytes(expanded)
    return tree, expanded


def parse(path, target="linux", std="c17", flags=(), receipt=None, save_input=None, build=None):
    return translation_unit(path, target, std, flags, receipt, save_input, build)[0]


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def source_text(name, data):
    if not re.fullmatch(rb"[\x20-\x7e\r\n\t]+", data):
        raise Unsupported("the independent reader needs printable ASCII, tabs and line breaks")
    lines = " ++\n        ".join("b" + json.dumps(line.decode("ascii")) for line in data.splitlines(True))
    return f"    fn Expanded::{name} → Source::Text {{\n        {lines}\n    }}"


def source_read(name, imports=(), types=(), *, header=None, local=None):
    """Derive each imported prototype from the definition checked for that symbol."""
    args = f'b"{name}", Expanded::{name}'
    if imports or types or header or local is not None:
        env = header or environment(types)
        ports = ", ".join(f'Imported::{key}.prototype(b"{key}")' for key in imports)
        if local is not None:
            hint = "true" if local else "false"
            return f"Source::read_internal({env}, [{ports}], {hint}, {args})"
        return f"Source::read_in({env}, [{ports}], {args})"
    return f"Source::read({args})"


def source_match(name, imports=(), types=(), alias=None, *, header=None, local=None, proof="Refl()"):
    ident = alias or name
    read = source_read(name, imports, types, header=header, local=local)
    body = f"\n        {proof}\n    " if len(proof) > 60 else f" {proof} "
    return f"    theorem Parsed::{ident}: {read} = Some(Imported::{ident}) {{{body}}}"


def source_proof(name, data, imports=(), types=()):
    """Reparse the definition with Heather's own lexer, grammar and type rules."""
    return source_text(name, data) + "\n\n" + source_match(name, imports, types)


def assumptions(data, widths):
    """Expose additional project typedefs. Keep the reader's standard names fixed."""
    names = set(re.findall(rb"[A-Za-z_][A-Za-z0-9_]*", data))
    fixed = {"uint8_t", "uint16_t", "uint32_t", "uint64_t", "size_t", "z_size_t"}
    return {t: widths[t] for word in sorted(names) if (t := word.decode()) in widths and t not in fixed}


def program_inputs(bodies, receipt, expanded, widths):
    """Record the selected bytes and types of every callee before the caller."""
    for key in bodies:
        detail = receipt if key == receipt["function"] else receipt["dependencies"][key]
        data = expanded[slice(*detail["definition"])]
        detail["definition_sha256"] = sha256(data)
        detail["typedefs"] = assumptions(data, widths)
        yield key, detail, data


def program_proofs(bodies, receipt, expanded, widths, headers=None):
    """Quote the definition of every callee before the caller."""
    proofs = []
    for key, detail, data in program_inputs(bodies, receipt, expanded, widths):
        if headers:
            proofs.append(headers.header(detail, data))
        proofs.append(source_text(key, data))
        local = detail.get("inline", False) if detail["storage"] == "static" else None
        proofs.append(source_match(key, detail["imports"], header=types_for(detail), local=local))
    return proofs


def render(heading, uses, pieces, request=None, *, namespace="C"):
    if request:
        use, proofs = verification(*request)
        uses += "\n" + use
        pieces.extend(proofs)
        namespace = "C::Candidate"
    return f"{heading}\n{uses}\n\nnamespace {namespace} {{\n" + "\n\n".join(pieces) + "\n}\n"


def memory_module(reader, name, data, receipt, term, mode, request):
    receipt["typedefs"] = assumptions(data, reader.widths)
    pieces = [term]
    unit = "driver" if mode == "driver" else "read"
    uses = f"import examples::c::store::{unit};"
    if reader.headers:
        pieces.append(reader.headers.header(receipt, data))
        uses += "\nimport examples::c::source::typedef;"
    env = types_for(receipt)
    read = f'Source::read_{mode}({env}, b"{name}", Expanded::{name})'
    equality = f"    theorem Parsed::{name}: {read} = Some(Imported::{name}) {{ Refl() }}"
    pieces.extend([source_text(name, data), equality])
    return render(f"// Generated by examples/c/read.py --{mode}. Check the input before relying on a proof.",
                  uses, pieces, request)


def procedure_module(reader, name, expanded, receipt, request=None):
    """Check the Clang header, qualifiers, loads and stores against the expanded definition."""
    proc = reader.procedure(name, receipt)
    data = expanded[slice(*receipt["definition"])]
    receipt["definition_sha256"] = sha256(data)
    return memory_module(reader, name, data, receipt, proc, "procedure", request)


def driver_module(reader, name, expanded, receipt, request=None):
    """Import a sequence of direct calls with the preceding external prototypes."""
    fn = reader.select(name)
    *params, body = fn["inner"]
    if body["kind"] != "CompoundStmt" or fn.get("variadic") or not body.get("inner"):
        refuse(fn, "expected an unannotated caller")
    width = reader.width(fn, spelling(fn["type"]).split(" (", 1)[0])
    names = [p.get("name", "") for p in params]
    if any(not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", ident) for ident in names):
        refuse(fn, "expected ASCII parameter names")
    formals = [reader.parameter(p, True) for p in params]
    header = ", ".join(f'(b"{p["name"]}", {f.formal(p)})' for p, f in zip(params, formals))
    slots = {p["id"]: i for i, p in enumerate(params)}
    *calls, ret = body["inner"]
    if ret["kind"] != "ReturnStmt":
        refuse(ret, "expected a final return")
    last, = children(ret, 1)

    def direct(node):
        if node["kind"] != "CallExpr":
            refuse(node, "expected a direct call")
        fun, *args = node["inner"]
        if fun.get("castKind") != "FunctionToPointerDecay":
            refuse(fun, "expected a direct function reference")
        ref, = children(fun, 1)
        if ref["kind"] != "DeclRefExpr" or ref["referencedDecl"]["kind"] != "FunctionDecl":
            refuse(ref, "expected a function declaration")
        return ref["referencedDecl"]["id"], args

    steps = [direct(n) for n in [*calls, last]]
    needed = {key for key, _ in steps}
    positions = sorted(reader.position[k] for k in needed if k in reader.position)
    decls = [reader.decls[i] for i in positions]
    if len(decls) != len(needed):
        refuse(fn, "missing external declarations")
    ports = []
    symbols = {}
    for i, d in enumerate(decls):
        if (d.get("variadic") or d.get("storageClass") or "includedFrom" in d.get("loc", {})
                or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", d["name"])):
            refuse(d, "expected a plain external prototype in the main file")
        ps = d.get("inner", [])
        fs = [reader.parameter(p, True) for p in ps]
        inputs = ", ".join(f.formal(p) for p, f in zip(ps, fs))
        ty = spelling(d["type"]).split(" (", 1)[0]
        out = None if ty == "void" else reader.width(d, ty)
        result = "None" if out is None else f"Some({out})"
        port = f"Store::Port::mk([{inputs}], {result})"
        symbols[d["id"]] = i, port, fs, out
        ports.append(f'(b"{d["name"]}", {port})')

    def invoke(step, expected):
        key, args = step
        i, port, fs, out = symbols[key]
        if out != expected or len(args) != len(fs):
            refuse(fn, "wrong result or argument count in caller")
        values = []
        for arg, target in zip(args, fs):
            if target.pointer and arg.get("castKind") == "NoOp":
                arg, = children(arg, 1)
            if arg.get("castKind") != "LValueToRValue":
                refuse(arg, "expected an unchanged argument")
            ref, = children(arg, 1)
            index = slots.get(ref.get("referencedDecl", {}).get("id"))
            if ref["kind"] != "DeclRefExpr" or index is None:
                refuse(ref, "expected a parameter of this caller")
            src = formals[index]
            if src.pointer != target.pointer or src.width != target.width or (src.const and not target.const):
                refuse(ref, "incompatible parameter forwarding")
            values.append(slot(index))
        return Call("Store::Call::mk", (port, slot(i), "Refl()", arguments(values)))

    before = ", ".join(str(invoke(s, None)) for s in steps[:-1])
    code = Call("Store::Driver::mk", (f"[{before}]", invoke(steps[-1], width)))
    dispatch = Call("Source::Dispatcher::mk", (f"[{', '.join(ports)}]", f"Store::Header::mk([{header}], [])",
                                               width, code))
    term = f"    fn Imported::{name} → Source::Dispatcher {{\n        {dispatch.render(8)}\n    }}"
    start, end = span(decls[0])[0], span(fn)[1]
    data = expanded[start:end]
    receipt.update({"function": name, "definition": span(fn), "with_prototypes": [start, end],
                    "definition_sha256": sha256(expanded[slice(*span(fn))]), "with_prototypes_sha256": sha256(data),
                    "imports": [p["name"] for p in decls], "result_bits": width})
    return memory_module(reader, name, data, receipt, term, "driver", request)


def memory_candidate(tree, target, name, expanded, mode=None, contract=None):
    return Reader(tree, target).memory(name, expanded, mode, contract)


def module(functions, proofs=(), imported=None, request=None, *, headers=False):
    uses = "import examples::c::source::read;" if proofs else "import examples::c::statements;"
    if headers:
        uses += "\nimport examples::c::source::typedef;"
    if imported:
        uses += f"\nimport examples::c::{imported};"
    return render("// Generated by examples/c/read.py. Check the input before relying on a proof.",
                  uses, [*functions, *proofs], request)


def program_proposal(reader, name, expanded):
    """Recover typed bodies and their typedef inputs for the C proof generator."""
    detail = {"mode": "function"}
    bodies = reader.program(name, detail)
    for _, item, data in program_inputs(bodies, detail, expanded, reader.widths):
        reader.headers.annotate(item, data)
    return detail, bodies


def load(tree, target, name, expanded, mode, contract=None, *, scalar_policy=None, both=False):
    """Require a checked reading of the selected bytes in every mode."""
    if contract:
        required = proof_mode(contract)
        if mode and mode != required:
            raise Unsupported(f"the {contract} proof needs the {required} reader")
        mode = required
    reader = Reader(tree, target, type_source=expanded, digits=(both or contract in ORDERS) and mode in (None, "function"))
    if mode in ("procedure", "driver"):
        return reader.memory(name, expanded, mode, contract)
    try:
        if both or contract in ORDERS:
            import function_proof
            detail, bodies = program_proposal(reader, name, expanded)
            return function_proof.module(detail, expanded, target, contract, bodies), detail
        detail = {"mode": "function"}
        bodies = reader.program(name, detail)
        proofs = program_proofs(bodies, detail, expanded, reader.widths, reader.headers)
        request = (contract, target, detail, expanded[slice(*detail["definition"])]) if contract else None
        return module(bodies.values(), proofs, request=request, headers=True), detail
    except Unsupported as refused:
        if mode == "function":
            raise
        try:
            return reader.memory(name, expanded)
        except Attempts as other:
            if scalar_policy:
                import scalar_source
                try:
                    return scalar_source.module(expanded, name, span(reader.select(name)), scalar_policy)
                except Unsupported:
                    pass  # Keep the more specific diagnostics of the other readers.
            raise Attempts([("function", Obstacle.snapshot(refused)), *other.errors]) from None


def obligations(detail):
    if "obligations" in detail:
        return detail["obligations"]
    name, claim = detail["function"], detail.get("contract")
    scalar = detail["mode"] == "scalar"
    namespace = "C::Candidate" if (claim and not scalar) or "gcc" in detail else "C"
    roots = [f"{namespace}::Parsed::{name}"]
    if scalar:
        roots.append(f"{namespace}::Symbol::{name}")
    if claim:
        roots.append(claim.get("theorem", claim["statement"]))
    return roots


def save_checked(directory, graph, expanded, receipt, *, both=False):
    """No success marker survives an incomplete check or replay."""
    from k1 import check

    directory.mkdir(parents=True)
    path = directory / "loaded.hthr"
    wire = directory / "loaded.k1"
    metadata = directory / "receipt.json"
    path.write_text(graph)
    if both:
        receipt["obligations"] = obligations(receipt)
    (directory / "expanded.i").write_bytes(expanded)
    receipt.update({"graph_sha256": sha256(path.read_bytes()), "status": "unchecked"})
    metadata.write_text(json.dumps(receipt, indent=2) + "\n")
    try:
        checked = check(path, wire=wire, seconds=600, arena_fuel=3_000_000_000 if both else 100_000_000)
        if both:
            from rapid import slice_proof
            proof = slice_proof(path, wire, receipt["obligations"], allow_partial=False, ref_fuel=40_000_000)
            checked["proof"] = proof
        if graph.encode() != path.read_bytes() or expanded != (directory / "expanded.i").read_bytes():
            raise Unsupported("saved inputs changed while checking")
    except subprocess.CalledProcessError as e:
        if e.stdout:
            print(e.stdout, file=sys.stderr)
        if "gcc" in receipt:
            for item in [receipt, *receipt.get("dependencies", {}).values()]:
                start, end = item["definition"]
                print(f"{receipt['source']}:{item['gcc']['line']} {item['function']} "
                      f"uses expanded.i bytes [{start}, {end})", file=sys.stderr)
        if "contract" in receipt:
            name = receipt["contract"]["name"]
            raise Unsupported(f"Could not prove {name}. Inspect {directory} or try --load alone in a new directory.") from None
        raise Unsupported(f"Heather refused the import or replay. Inspect {directory}.") from None
    status = "contract checked" if "contract" in receipt else "import checked"
    receipt.update({"status": status, "checked": checked, "wire_sha256": sha256(wire.read_bytes())})
    metadata.write_text(json.dumps(receipt, indent=2) + "\n")
    if both:
        print(f'Both kernels replayed {proof["ref"]["entries"]} entries for {", ".join(proof["roots"])}.')
    label = receipt["mode"].replace("_", " ")
    print(f"Checked {label} {receipt['function']} against the expanded C. See {path}.")
    if "contract" in receipt:
        claim = receipt["contract"]
        print(f"Proved {claim['statement']}. See {claim['rule']} for the call assumptions.")
        if "step" in claim:
            print(f"Starting at {claim['seed']}, update acc to {claim['step']} in {claim['accumulator_bits']} bits.")
        if "arena_only" in claim:
            print(f"Only the arena also checked agreement with the benchmark in {claim['arena_only']}.")
    else:
        print("This checks the import. Behavior still needs a proof.")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source", type=Path)
    cli.add_argument("function", nargs="?")
    cli.add_argument("--list", action="store_true", help="show candidates and the first obstacle for each refusal")
    cli.add_argument("--load", type=Path, metavar="DIR",
                     help="check one import and arena replay, save the inputs and evidence in a new directory")
    cli.add_argument("--both", action="store_true",
                     help="with --load, also require both kernels to replay the import and any contract")
    claims = cli.add_mutually_exclusive_group()
    claims.add_argument("--fold", nargs=2, metavar=("SEED", "STEP"),
                        help="with --load, prove a left fold over an array in both kernels, e.g. --fold 0 'acc + x'")
    claims.add_argument("--infer-fold", action="store_true",
                        help="with --load, infer a seed and update from the C and prove the fold in both kernels")
    claims.add_argument("--infer-paths", action="store_true",
                        help="with --load, infer a scalar leaf's result and exact source step count in both kernels")
    claims.add_argument("--prove-as", choices=[*CONTRACTS, *ORDERS, "defined"],
                     help="with --load, require a proof of this source contract on the imported definition")
    cli.add_argument("--target", choices=TARGETS, help="default: linux")
    cli.add_argument("--std", choices=DIALECTS, help="default: c17")
    cli.add_argument("--database", type=Path, help="select flags from compile_commands.json")
    cli.add_argument("--gcc-info", action="store_true",
                     help="with --database and --load, use GCC's catalogue and Heather's parser without Clang")
    cli.add_argument("--build-warnings", action="store_true",
                     help="with --database, use the build's warning flags and retain diagnostics in the receipt")
    cli.add_argument("--entry", type=int, help="zero-based database index for a particular build")
    cli.add_argument("--sysroot", type=Path)
    cli.add_argument("--receipt", type=Path, help="write the commands, version and hashes as JSON")
    cli.add_argument("--save-input", type=Path, help="save the exact preprocessed input as a .i file")
    cli.add_argument("--source-proof", action="store_true",
                     help="emit a theorem to check the definition bytes in Heather's smaller grammar")
    memory = cli.add_mutually_exclusive_group()
    memory.add_argument("--procedure", action="store_true",
                        help="read a void procedure over byte arrays and check its definition bytes")
    memory.add_argument("--driver", action="store_true",
                        help="read a straight-line caller and the external prototypes it uses")
    memory.add_argument("--scalar", action="store_true",
                        help="let Heather read one int or unsigned return expression directly after preprocessing")
    cli.add_argument("--wrap", action="store_true", help="use signed wraparound for --scalar without a database")
    cli.add_argument("-I", dest="includes", action="append", default=[])
    cli.add_argument("-D", dest="defines", action="append", default=[])
    args = cli.parse_args()
    if args.infer_paths:
        if not args.load:
            cli.error("--infer-paths requires --load DIR")
        args.prove_as = INFER_PATHS
        args.both = True
    if args.fold or args.infer_fold:
        if not args.load:
            cli.error(("--fold" if args.fold else "--infer-fold") + " requires --load DIR")
        args.prove_as = Fold(*args.fold) if args.fold else INFER_FOLD
        args.both = True
    if args.list == bool(args.function):
        cli.error("select one function or use --list")
    if (args.source_proof or args.procedure or args.driver) and args.list:
        cli.error("--source-proof, --procedure and --driver require a function")
    if args.load and (args.list or args.receipt or args.save_input):
        cli.error("--load takes a function and already saves its receipt and expanded input")
    if args.both and not args.load:
        cli.error("--both requires --load DIR")
    if args.prove_as and not args.load:
        cli.error("--prove-as requires --load DIR")
    if args.prove_as == "defined":
        if args.procedure or args.driver:
            cli.error("defined needs the scalar reader")
        args.scalar = True
    if args.scalar and (args.gcc_info or args.build_warnings or args.source_proof or
                        args.prove_as not in (None, "defined")):
        cli.error("--scalar reads the expanded text directly and supports --prove-as defined")
    if args.wrap and (not args.scalar or args.database):
        cli.error("--wrap requires --scalar without a database")
    if args.gcc_info:
        if not args.load or not args.database:
            cli.error("--gcc-info requires --database and --load DIR")
        if args.driver or args.prove_as == "copy_find":
            cli.error("the GCC catalogue reader does not select a driver's external prototypes")
    if args.build_warnings and not (args.database and (args.receipt or args.load)):
        cli.error("--build-warnings requires --database and either --receipt or --load")
    if args.load:
        from k1 import ROOT
        if Path.cwd() != ROOT:
            cli.error("run --load from the Heather repository root")
        if args.load.exists():
            cli.error("--load needs a new output directory")
    flags = ["-I" + x for x in args.includes] + ["-D" + x for x in args.defines]
    if args.sysroot:
        flags.append("--sysroot=" + str(args.sysroot))
    try:
        paths = [p.resolve() for p in (args.source, args.database, args.receipt, args.save_input) if p]
        if len(set(paths)) != len(paths):
            raise Unsupported("use separate files for all inputs and outputs")
        build = None
        target, std = args.target or "linux", args.std or "c17"
        if args.database:
            if args.target or args.std or flags:
                raise Unsupported("do not override flags or the target from a compilation database")
            build = Compilation.select(args.database, args.source, args.entry)
            probe = invoke(build.probe, b"", build.directory)
            if args.scalar:
                from scalar_source import integer_profile
                target, std = integer_profile(probe)
            else:
                target, std = profile(probe)
        elif args.entry is not None:
            raise Unsupported("--entry requires --database")
        mode = ("procedure" if args.procedure else "driver" if args.driver else
                "function" if args.source_proof else None)
        receipt = {} if args.receipt or args.load or mode or args.scalar else None
        if args.gcc_info:
            import gcc_load
            graph, expanded = gcc_load.load(args.source, build, target, std, args.function, mode, args.prove_as,
                                            receipt, both=args.both)
            if receipt.get("parse_diagnostics"):
                print(receipt["parse_diagnostics"], file=sys.stderr)
            save_checked(args.load, graph, expanded, receipt, both=args.both)
            return
        if args.scalar:
            import scalar_source
            if args.wrap and args.source.suffix != ".i":
                flags.append("-fwrapv")
            _, expanded = preprocess(args.source, target, std, flags, receipt, build)
            if receipt["preprocess"] and not build:
                program = receipt["preprocess"][0]
                receipt["clang_version"] = invoke([program, "--version"]).decode().splitlines()[0]
            if args.save_input:
                args.save_input.write_bytes(expanded)
            rows = scalar_source.candidates(receipt, expanded, listing=args.list)
            if not args.list:
                loc = scalar_source.location(rows, args.function)
                policy = scalar_source.overflow(build.argv) if build else "wrap" if args.wrap else "strict"
                proof = (target, std) if args.prove_as == "defined" else None
                graph, detail = scalar_source.module(expanded, args.function, loc, policy, proof)
                receipt.update(detail)
        else:
            with tempfile.TemporaryFile() as dump:
                tree, expanded = translation_unit(args.source, target, std, flags, receipt, args.save_input, build,
                                                  build_warnings=args.build_warnings, dump=dump)
                if args.build_warnings and receipt.get("parse_diagnostics"):
                    print(receipt["parse_diagnostics"], file=sys.stderr)
                if args.load or mode:
                    from scalar_source import overflow
                    policy = overflow(build.argv) if build else "strict"
                    graph, detail = load(tree, target, args.function, expanded, mode, args.prove_as,
                                         scalar_policy=policy, both=args.both)
                    receipt.update(detail)
                elif args.list:
                    rows = Reader(tree, target).inventory(expanded)
                    from scalar_source import intervals
                    for row in rows:
                        if "outside" in row and "mode" not in row:
                            try:
                                intervals(expanded, row["definition"], row["function"])
                                row["mode"] = "scalar"
                            except Unsupported:
                                pass
                else:
                    bodies = Reader(tree, target).program(args.function, receipt)
                    graph = module(bodies.values())
                if receipt is not None:
                    receipt["selection"] = {"function": args.function, "declarations": len(tree.ranges),
                                            "reads": tree.reads}
        if args.load:
            save_checked(args.load, graph, expanded, receipt, both=args.both)
            return
        if args.list:
            if receipt is not None:
                receipt["functions"] = rows
            for row in rows:
                uses = ", ".join(row.get("dependencies", []))
                status = row.get("outside", f"candidate (uses {uses})" if uses else "candidate")
                if "mode" in row:
                    status = f"candidate (--{row['mode']})"
                print(f'{row["definition"][0]:8}  {row["function"]:<24} {status}')
            count = sum("outside" not in row or "mode" in row for row in rows)
            print(count, "candidates among", len(rows), "definitions")
        else:
            if receipt is not None:
                receipt["graph_sha256"] = sha256(graph.encode())
            print(graph, end="")
        if args.receipt:
            args.receipt.write_text(json.dumps(receipt, indent=2) + "\n")
    except (Attempts, Obstacle) as e:
        sys.exit(f"{args.source}: {explain(e, args.function, expanded)}")
    except (OSError, ValueError, KeyError, RuntimeError, subprocess.TimeoutExpired) as e:
        sys.exit(f"{args.source}: {e}")


if __name__ == "__main__":
    main()
