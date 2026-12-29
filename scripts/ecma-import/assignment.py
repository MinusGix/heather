"""Read the branch join and the Reference Record update in assignment."""
from dataclasses import dataclass
import re
from textwrap import indent

from source import PARAMETER, PRODUCTIONS


# This branch is common to all four rules. Anonymous definitions have
# distinct ordinary and named evaluation. All other expressions are read.
RIGHT = """fn RightHand::for_target<S>(right: RightHand<S>, identifier: Option<JSString>) → Eval<S, Value> {
    match (right, identifier) {
        (Anonymous(make), Some(name)) => make(Some(name)).map(Object),
        _ => right.operand().read(),
    }
}"""


@dataclass(frozen=True)
class Truth:
    expected: bool

    def code(self):
        return ("" if self.expected else "! ") + "host.to_boolean(read.value)"


@dataclass(frozen=True)
class Neither:
    first: str
    second: str

    def code(self):
        return f"! (read.value == {self.first} || read.value == {self.second})"


@dataclass(frozen=True)
class Assignment:
    name: str
    keep: Truth | Neither

    def emit(self):
        host = ",\n    host: Host" if isinstance(self.keep, Truth) else ""
        return f"""fn AssignmentOps::{self.name}<S, R, K>(
    ops: AssignmentOps<S, R, K>{host},
    left: LeftHand<S, R>,
    right: RightHand<S>,
) → Eval<S, Value> {{
    let l_ref <- left.evaluate;
    let read <- ops.get_value(l_ref);
    if {self.keep.code()} {{
        Eval::pure(read.value)
    }} else {{
        let r_val <- right.for_target(left.identifier);
        <- ops.put_value(read.reference, r_val);
        Eval::pure(r_val)
    }}
}}"""


@dataclass(frozen=True)
class Simple:
    name: str
    error: str | None

    def emit(self):
        write = """let r_val <- right.for_target(left.identifier);
<- ops.put_value(l_ref, r_val);
Eval::pure(r_val)"""
        web = "_"
        if self.error:
            web = "web_compat"
            write = f"""if web_compat {{
    ops.error({self.error})
}} else {{
{indent(write, '    ')}
}}"""
        return f"""fn PropertyOps::{self.name}<S>(
    ops: PropertyOps<S>,
    target: AssignmentTarget<S>,
    right: RightHand<S>,
) → Eval<S, Value> {{
    match target {{
        Single(left, {web}) => {{
            let l_ref <- left.evaluate;
{indent(write, '            ')}
        }},
        Pattern(destructure) => {{
            let r_val <- right.operand().read();
            <- destructure(r_val);
            Eval::pure(r_val)
        }},
    }}
}}"""


def assignment(algorithm, values, *, simple_only=False):
    """Check a shared control-flow pattern, binding locals by role. The
    operator name comes from the grammar and the guard from the steps."""
    steps = iter(enumerate(algorithm.steps, 1))
    method = PRODUCTIONS[algorithm.clause][algorithm.production]

    def accept(pattern):
        number, line = next(steps, (len(algorithm.steps) + 1, "<end>"))
        # A source id is an anchor. Other directives can affect semantics.
        text = re.sub(r'^(\s*1\. )\[id="[a-z0-9-]+"\] ', r'\1', line)
        match = re.fullmatch(pattern, text)
        if not match:
            raise ValueError(f"step {number}: unexpected assignment step {line!r}")
        return match.groups()

    def bind(depth, expression, names):
        prefix = "  " * depth + "1. Let "
        name, = accept(re.escape(prefix) + f"({PARAMETER.pattern})" + re.escape(" be " + expression + "."))
        if name in names:
            raise ValueError(f"shadowed binding {name}")
        return name

    def write(depth, ref, *bound):
        prefix = "  " * depth + "1. "
        accept(re.escape(prefix + "If IsAnonymousFunctionDefinition(|AssignmentExpression|) is *true* and "
                         "IsIdentifierRef of |LeftHandSideExpression| is *true*, then"))
        name = bind(depth + 1, "the StringValue of |LeftHandSideExpression|", (ref, *bound))
        named = bind(depth + 1, f"? NamedEvaluation of |AssignmentExpression| with argument {name}", (ref, *bound, name))
        accept(re.escape(prefix + "Else,"))
        other = bind(depth + 1, "? Evaluation of |AssignmentExpression|", (ref, *bound))
        result = bind(depth + 1, f"? GetValue({other})", (ref, *bound, other))
        if named != result:
            raise ValueError("both branches must bind the same right value")
        accept(re.escape(prefix + f"Perform ? PutValue({ref}, {result})."))
        accept(re.escape(prefix + f"Return {result}."))

    def finish():
        if next(steps, None) is not None:
            raise ValueError("extra step after assignment return")

    if algorithm.name == "=":
        accept(re.escape("1. If |LeftHandSideExpression| is neither an |ObjectLiteral| nor an |ArrayLiteral|, then"))
        ref = bind(1, "? Evaluation of |LeftHandSideExpression|", ())
        error = None
        if not simple_only:
            error, = accept(re.escape("  1. If the AssignmentTargetType of |LeftHandSideExpression| is ~web-compat~, ")
                            + r"throw a \*(ReferenceError|TypeError)\* exception\.")
        write(1, ref)
        pattern = bind(0, "the |AssignmentPattern| that is covered by |LeftHandSideExpression|", ())
        other = bind(0, "? Evaluation of |AssignmentExpression|", (pattern,))
        result = bind(0, f"? GetValue({other})", (pattern, other))
        accept(re.escape(f"1. Perform ? DestructuringAssignmentEvaluation of {pattern} with argument {result}."))
        accept(re.escape(f"1. Return {result}."))
        finish()
        return Simple(method, error)

    ref = bind(0, "? Evaluation of |LeftHandSideExpression|", ())
    val = bind(0, f"? GetValue({ref})", (ref,))
    condition, = accept(r"1\. If (.+), return " + val + r"\.")
    if truth := re.fullmatch(r"ToBoolean\(" + val + r"\) is \*(true|false)\*", condition):
        guard = Truth(truth[1] == "true")
    elif test := re.fullmatch(val + r" is neither (.+) nor (.+)", condition):
        if any(name not in values for name in test.groups()):
            raise ValueError(f"step 3: unsupported value in {condition}")
        guard = Neither(values[test[1]], values[test[2]])
    else:
        raise ValueError(f"step 3: unsupported condition {condition}")

    write(0, ref, val)
    finish()
    return Assignment(method, guard)
