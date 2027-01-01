"""Propose a reusable literal for a parsed library of linked-record methods.

The C front end supplies a candidate only. Clients must check the resulting
Library for equality with the independent Heather reader, including the
headers, argument bindings and every field path in every function body.
"""

import json
import re

from k1 import require
from read import children, clang_command, frontend_args, invoke


def literal(name):
    require(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", name), "expected an ASCII C identifier")
    return f'b"{name}"'


def strip(node):
    """The independent reader checks implicit qualifier conversions again."""
    while node["kind"] == "ImplicitCastExpr":
        inner, = children(node, 1)
        add_const = node["type"]["qualType"] == "const " + inner["type"]["qualType"]
        require(node["castKind"] in ("LValueToRValue", "FunctionToPointerDecay")
                or (node["castKind"] in ("NoOp", "BitCast") and add_const), "unexpected conversion")
        node = inner
    return node


def array(xs):
    return "[" + ", ".join(xs) + "]"


class Function:
    def __init__(self, params, fields, known):
        self.args = {p["id"]: i for i, p in enumerate(params)}
        self.fields = fields
        self.known = known

    def member(self, n):
        require(n["kind"] == "MemberExpr" and n["isArrow"], "expected pointer member")
        base, = children(n, 1)
        return self.value(base), self.fields[n["referencedMemberDecl"]]

    def value(self, node):
        n = strip(node)
        if n["kind"] == "DeclRefExpr":
            return 'Value::arg(%d)' % self.args[n["referencedDecl"]["id"]]
        base, offset = self.member(n)
        return f"Value::follow({base},{offset})"

    def call(self, node, want):
        callee, *args = node["inner"]
        ref = strip(callee)
        require(ref["kind"] == "DeclRefExpr", "direct call required")
        ty, var = self.known[ref["referencedDecl"]["id"]]
        require(ty == want, "wrong kind of call")
        return f"{ty}::call({array(self.value(x) for x in args)},{var})"

    def test(self, node):
        if node["kind"] == "CallExpr":
            return self.call(node, "Test")
        require(node["kind"] == "BinaryOperator" and node["opcode"] == "==", "expected equality")
        x, y = children(node, 2)
        return f"Test::equal({self.value(x)},{self.value(y)})"

    def code(self, stmt):
        kind = stmt["kind"]
        if kind == "CallExpr":
            return self.call(stmt, "Code")
        if kind == "IfStmt":
            count = 3 if stmt.get("hasElse") else 2
            test, yes, *no = children(stmt, count)
            other = self.code(no[0]) if no else "Code::skip"
            return f"Code::branch({self.test(test)},{self.code(yes)},{other})"
        if kind == "CompoundStmt":
            result = None
            for child in reversed(stmt.get("inner", [])):
                step = self.code(child)
                result = step if result is None else f"Code::seq({step},{result})"
            return result or "Code::skip"
        require(kind == "BinaryOperator" and stmt["opcode"] == "=", "expected assignment")
        dst, src = children(stmt, 2)
        base, off = self.member(dst)
        return f"Code::put({base},{off},{self.value(src)})"

    def body(self, ret, stmt, pointer):
        require(stmt["kind"] == "CompoundStmt", "whole body required")
        if ret == "void":
            return "Code", "change", self.code(stmt)
        end, = children(stmt, 1)
        require(end["kind"] == "ReturnStmt", "expected return")
        expr, = children(end, 1)
        if ret == "int":
            return "Test", "predicate", self.test(expr)
        require(ret == pointer, "unsupported return type")
        return "Value", "pointer", self.value(expr)


def render(tree):
    """Quote resolved Clang declaration identities as ordinary Heather data."""
    records = [n for n in tree["inner"] if n["kind"] == "RecordDecl" and not n.get("isImplicit")]
    require(len(records) == 1 and records[0]["tagUsed"] == "struct", "expected one struct definition")
    record, = records
    members = record["inner"]
    pointer = "struct " + record["name"] + " *"
    require(all(n["kind"] == "FieldDecl" and n["type"]["qualType"] == pointer for n in members),
            "expected self-referential pointer members")
    fields = {n["id"]: 8 * i for i, n in enumerate(members)}
    shape = f'Shape::mk({literal(record["name"])},{array(literal(n["name"]) for n in members)})'
    known, declarations, definitions = {}, [], []
    for func in tree["inner"]:
        if func["kind"] != "FunctionDecl":
            continue
        *params, stmt = func["inner"]
        formal = []
        for p in params:
            ty = p["type"]["qualType"]
            require(p["kind"] == "ParmVarDecl" and ty in (pointer, "const " + pointer), "unsupported formal")
            formal.append('Formal::mk(%s,%s)' % (literal(p["name"]), str(ty != pointer).lower()))
        local = func.get("storageClass") == "static"
        require(local == bool(func.get("inline")), "expected static inline or ordinary function")
        ret = func["type"]["qualType"].split("(", 1)[0].strip()
        ty, constructor, body = Function(params, fields, known).body(ret, stmt, pointer)
        var = f"routine_{len(known)}"
        known[func["id"]] = (ty, var)
        declarations.append(f"    fn {var} → {ty} {{ {body} }}")
        definitions.append(f'Definition::mk({literal(func["name"])},{str(local).lower()},'
                           f'{array(formal)},Body::{constructor}({var}))')
    declarations.append(f"    fn lib → Library {{ Library::mk({shape},{array(reversed(definitions))}) }}")
    return "\n".join(declarations)


def propose(decl, sources, *, target="linux"):
    data = b"\n".join([decl, *sources]) + b"\n"
    command = frontend_args(clang_command(target, "gnu11"))
    return render(json.loads(invoke(command, data)))
