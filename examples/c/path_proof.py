"""Ask Heather to follow the imported statements for symbolic inputs."""

from compile_commands import Unsupported


def parameters(widths):
    names = [f"x{i}" for i in range(len(widths))]
    params = ", ".join(f"{x}: BitVec({w})" for x, w in zip(names, widths))
    bind = f"({params})" if names else ""
    call = f"({', '.join(names)})" if names else ""
    args = "()"
    for x in reversed(names):
        args = f"({x}, {args})"
    return bind, call, args


def verification(detail, definition, space, label):
    if detail["imports"] or any(a.kind != "word" for a in definition.arguments):
        raise Unsupported("path inference needs a leaf with only unsigned word parameters")
    widths = [a.width for a in definition.arguments]
    bind, call, args = parameters(widths)
    subject = f"{label}::subject"
    function = "Imported::" + detail["function"]
    stmt = f"{label}::computed.stmt"
    run = "execution" + call
    stmt_type = f"Flow::Measured({label}::scope.signature(), {stmt}, {args})"
    statement = (f"Source::Syntax::Timed({subject}, {function}, (), {args}, "
                 f"{run}.steps, {run}.value)")
    detail["contract"] = {
        "name": "paths", "statement": statement, "inferred": True,
        "argument_bits": widths, "result_bits": definition.width, "subject": subject,
        "rule": "examples/c/tactic/timed.hthr", "theorem": f"{space}::verified",
    }
    return [f"""    fn execution{bind} → {stmt_type} {{
        Flow::Execution::measure(c_execute({stmt}, {args}))
    }}""", f"""    theorem verified{bind}: {statement} {{
        {run}.certify({subject}, {label}::closed, {label}::loaded, ())
    }}"""]
