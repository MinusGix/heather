"""Syntactic counts in Clang's tree, independent of whether we can import the body.

These are properties of the printed AST, including macro expansions and
unevaluated operands. They say nothing about paths, effects or aliasing.
"""


def strip(n):
    while n.get("kind") in ("ImplicitCastExpr", "ParenExpr") and len(n.get("inner", [])) == 1:
        n = n["inner"][0]
    return n


def features(body):
    found = set()
    stmts = body.get("inner", [])
    if len(stmts) == 1:
        stmt = stmts[0]
        args = stmt.get("inner", [])
        if stmt["kind"] == "ReturnStmt" and args:
            found.add("one return expression")
            if strip(args[0])["kind"] == "MemberExpr":
                found.add("just return a member")
        if stmt["kind"] == "BinaryOperator" and stmt.get("opcode") == "=":
            if strip(args[0])["kind"] == "MemberExpr":
                found.add("just assign a member")
    todo = [body]
    while todo:
        expr = todo.pop()
        kind = expr.get("kind")
        args = expr.get("inner", [])
        todo.extend(args)
        if kind == "CallExpr":
            found.add("call")
            if not args or strip(args[0]).get("referencedDecl", {}).get("kind") != "FunctionDecl":
                found.add("call without a direct function name")
        if kind in ("WhileStmt", "DoStmt", "ForStmt"):
            found.add("loop")
        if kind == "MemberExpr":
            found.add("member")
        if kind == "ArraySubscriptExpr":
            found.add("subscript")
        if kind == "UnaryOperator" and expr.get("opcode") == "*":
            found.add("unary *")
        if (kind == "CompoundAssignOperator" or
                kind == "BinaryOperator" and expr.get("opcode") == "=" or
                kind == "UnaryOperator" and expr.get("opcode") in ("++", "--")):
            found.add("assignment or increment")
            if strip(args[0]).get("kind") == "MemberExpr":
                found.add("member as assignment or increment target")
        if kind in ("SwitchStmt", "GotoStmt", "IndirectGotoStmt", "AtomicExpr", "GCCAsmStmt", "MSAsmStmt"):
            found.add(kind)
    return sorted(found)
