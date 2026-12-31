"""Use a Clang tree to propose a compact witness, independently re-read from C in Heather.

We keep arithmetic out of this pass. The checker handles conversions,
operator precedence, selected branches and the domain of definition.
"""

import json
import re

from accessors import ID
from read import Reader, Unsupported, clang_command, frontend_args, invoke, sha256, spelling

UNARY = {"+": "plus", "-": "negate", "~": "invert", "!": "logical"}
BINARY = {"+": "add", "-": "sub", "<": "less", ">": "greater", "<=": "at_most", ">=": "at_least",
          "==": "equal", "!=": "different", "&": "band", "|": "bor", "^": "xor", "&&": "both", "||": "either"}
SC = "Source::Scalar::"
EX = SC + "Expr::"
INT = rb"(?:(?:signed|unsigned)(?:\s+int)?|int(?:\s+(?:signed|unsigned))?)"
TYPE = rb"(?:" + INT + b"|" + ID + rb")"
PARAM = TYPE + rb"\s+" + ID
PARAMS = rb"(?:void|" + PARAM + rb"(?:\s*,\s*" + PARAM + rb")?)"
FUNCTION = re.compile(TYPE + rb"\s+(?P<name>" + ID + rb")\s*\(\s*" + PARAMS + rb"\s*\)\s*"
                      rb"\{[^;{}]*?\breturn\b[^;{}]*;[^;{}]*\}")
ALIAS = re.compile(rb"(?m)^[ \t]*(typedef\s+" + INT + rb"\s+(" + ID + rb")\s*;)")


def kind(name):
    if name not in ("int", "unsigned int"):
        raise Unsupported(f"other arithmetic type {name}")
    return "true" if name == "unsigned int" else "false"


def expression(node, params):
    tag = node["kind"]
    kids = node.get("inner", [])
    unsigned = kind(spelling(node["type"]))
    if tag == "DeclRefExpr":
        ref = node["referencedDecl"]
        if ref["kind"] == "ParmVarDecl" and ref["id"] in params:
            return params[ref["id"]]
    if tag == "IntegerLiteral":
        n = int(node["value"])
        if 0 <= n < 2 ** 32:
            return f"{EX}number({unsigned}, {n})"
    if tag == "ParenExpr" or (tag == "ImplicitCastExpr" and node["castKind"] in ("IntegralCast", "LValueToRValue")):
        return expression(kids[0], params)
    op = node.get("opcode")
    if tag == "UnaryOperator" and op in UNARY and not node["isPostfix"]:
        return f"{EX}one({SC}Unary::{UNARY[op]}, {expression(kids[0], params)})"
    if tag == "BinaryOperator" and op in BINARY:
        return f"{EX}two({SC}Binary::{BINARY[op]}, {expression(kids[0], params)}, {expression(kids[1], params)})"
    if tag == "ConditionalOperator":
        return EX + "branch(" + ", ".join(expression(item, params) for item in kids) + ")"
    raise Unsupported(f"outside the scalar expression language at {tag} {op or ''}".rstrip())


def witness(name, fragments, target, std):
    cmd = frontend_args(clang_command(target, std), warnings=("-Werror", "-Wno-unused-parameter"))
    tree = json.loads(invoke(cmd, b"\n".join(fragments.values()) + b"\n"))
    reader = Reader(tree, target)
    fn = reader.select(name)
    aliases = {d["name"]: spelling(d["type"]) for d in reader.decls
               if d["kind"] == "TypedefDecl" and not d.get("isImplicit")}
    ty = fn["type"]["qualType"].split(" (", 1)[0]
    unsigned = kind(aliases.get(ty, ty))
    args, params = [], {}
    for d in fn["inner"]:
        if d["kind"] == "CompoundStmt":
            body = d["inner"]
        elif (d["kind"] == "ParmVarDecl" and not d.get("inner") and len(args) < 2
              and re.fullmatch(ID, d.get("name", "").encode())):
            slot = ("first", "second")[len(args)]
            u = kind(spelling(d["type"]))
            args.append(f'{SC}Binding::mk(b"{d["name"]}", {u})')
            params[d["id"]] = f"{EX}{slot}({u})"
        else:
            raise Unsupported("expected a plain scalar parameter")
    if len(body) != 1 or body[0]["kind"] != "ReturnStmt" or len(body[0].get("inner", [])) != 1:
        raise Unsupported("expected one return expression")
    result = expression(body[0]["inner"][0], params)
    return f'{SC}Definition::mk(b"{name}", {unsigned}, [{", ".join(args)}], {result})'


def select(data, span, name, target, std):
    if not span:
        raise Unsupported("no unique scalar definition")
    start, end = span
    body = data[start:end]
    m = FUNCTION.fullmatch(body)
    if not m or m["name"] != name.encode():
        raise Unsupported("expected one scalar return statement")
    types = set(re.findall(ID, body.split(b"{", 1)[0]))
    found = {}
    for decl in ALIAS.finditer(data, 0, start):
        if decl[2] in types:
            if decl[2] in found:
                raise Unsupported("repeated typedef")
            found[decl[2]] = decl.span(1)
    spans = {f"alias{i}": pair for i, pair in enumerate(found.values())}
    spans["body"] = span
    fields = {k: data[slice(*v)] for k, v in spans.items()}
    ast = witness(name, fields, target, std)
    return dict(id=name, spans=spans, ast=ast, sha256={k: sha256(v) for k, v in fields.items()})
