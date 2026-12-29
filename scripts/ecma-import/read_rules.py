"""Two interpretations of the selected Evaluation steps.

The direct definition retains Evaluation and GetValue as distinct actions.
The traversal may combine a *matched* pair into a read. Heather checks
that this simpler tree really implements the direct definition.
"""
from dataclasses import dataclass
from typing import Literal

from source import REVISION


@dataclass(frozen=True)
class Pure:
    code: str
    kind: Literal["bool", "value", "reference or value"]


@dataclass(frozen=True)
class Evaluate:
    operand: str
    kind = "reference or value"


@dataclass(frozen=True)
class GetValue:
    reference: str
    to_boolean: bool = False

    @property
    def kind(self):
        return "bool" if self.to_boolean else "value"


@dataclass(frozen=True)
class Bind:
    step: int
    name: str | None  # Perform discards the result.
    term: Pure | Evaluate | GetValue


@dataclass(frozen=True)
class Return:
    step: int
    term: Pure | GetValue


@dataclass(frozen=True)
class Branch:
    step: int
    test: str
    yes: tuple["Instruction", ...]
    no: tuple["Instruction", ...]


Instruction = Bind | Return | Branch


def indent(lines):
    return ["    " + line for line in lines]


def value(term):
    return f"Boolean({term.code})" if term.kind == "bool" else term.code


def direct(body):
    lines = []
    for instruction in body:
        match instruction:
            case Branch(_, test, yes, no):
                lines.extend([f"if {test} {{", *indent(direct(yes)), "} else {", *indent(direct(no)), "}"])
            case Return(_, Pure() as term):
                lines.append(f"Eval::pure({value(term)})")
            case Return(_, GetValue(ref, False)):
                lines.append(f"{ref}.get_value()")
            case Bind(_, name, Evaluate(slot)):
                lines.append(f"let {name} <- {slot};")
            case Bind(_, name, Pure(code)):
                lines.append(f"let {name} := {code};")
            case Bind(_, name, GetValue(ref, True)):
                lines.append(f"let {name} := host.to_boolean((<- {ref}.get_value()));")
            case Bind(_, name, GetValue(ref, False)):
                prefix = f"let {name} " if name else ""
                lines.append(f"{prefix}<- {ref}.get_value();")
            case _:
                raise ValueError(f"step {instruction.step}: unsupported instruction")
    return lines


def read_tree(body):
    """Only the steps that consume their references by reading them qualify."""
    match body:
        case [Branch(_, test, yes, no)]:
            left, right = read_tree(yes), read_tree(no)
            if len(left) == len(right) == 1:
                return [f"Branch({test}, {left[0]}, {right[0]})"]
            return ["Branch(", *indent([test + ",", "{", *indent(left), "},", "{", *indent(right), "},"]), ")"]
        case [Return(_, Pure() as term)]:
            return [f"Yield({value(term)})"]
        case [Bind(_, name, Pure(code)), *tail]:
            return [f"let {name} := {code};", *read_tree(tail)]
        case [Bind(_, ref, Evaluate(slot)), Return(_, GetValue(other, False))] if ref == other:
            return [f"Read({slot})"]
        case [Bind(_, ref, Evaluate(slot)), Bind(step, name, GetValue(other, convert)), *tail] if ref == other:
            # Source locals have no digits, so readN is fresh.
            arg = f"read{step}" if convert else name or "_"
            lines = [f"let {name} := host.to_boolean({arg});"] if convert else []
            return [f"Take({slot}, λ {arg} => {{", *indent(lines + read_tree(tail)), "})"]
    raise ValueError(f"step {body[0].step}: the traversal needs Evaluation followed by GetValue of its result")


@dataclass(frozen=True)
class Form:
    name: str
    operands: tuple[str, ...]
    host: bool
    body: tuple[Instruction, ...]

    @property
    def variant(self):
        return "".join(word.capitalize() for word in self.name.split("_"))

    @property
    def arity(self):
        return len(self.operands)

    def parameters(self, kind):
        return ("host: Host, " if self.host else "") + ", ".join(self.operands) + ": " + kind

    def call(self, operands):
        receiver, *rest = ["host", *operands] if self.host else operands
        return f"{receiver}.{self.name}({', '.join(rest)}).as_operand()"

    def congruence(self):
        before, after = [self.call([f"{v}.{side}" for v in self.operands]) for side in ("before", "after")]
        try:
            lines = read_tree(self.body)
        except ValueError as error:
            raise ValueError(f"{self.name} {error}") from error
        if lines[0].startswith("let "):
            lines = ["{", *indent(lines), "}"]
        tree = "\n".join(indent(indent(lines)))
        return f"""theorem ReadPair::{self.name}<S>({self.parameters("ReadPair<S>")}, s: S):
    {before}.read().run(s) =
    {after}.read().run(s)
{{
    ReadRule::respects(
{tree},
        s,
    )
}}"""


def traversal(forms):
    """The local rewrite only needs a proof at a single root."""
    parts = [f"""// Derived from tc39/ecma262@{REVISION}, spec.html.
// © 2026 Ecma International. See LICENSE-ECMA. Regenerate with scripts/ecma-import/translate.py --write.
import self::contexts;

// Each read tree must interpret to the generated operator on both sets of operands."""]
    parts.extend(f.congruence() for f in forms)
    arms = ["        Input(_) => rewrite(e),", "        Literal(_) => rewrite(e),"]
    for form in forms:
        xs = "xyz"[:form.arity]
        changes = "abc"[:form.arity]
        params = ",\n    ".join(f"{a}: ValueRewrite({x}, host)" for a, x in zip(changes, xs))
        result = ", ".join(f"{a}.result" for a in changes)
        inputs = (["host"] if form.host else []) + [f"{a}.pair(input)" for a in changes] + ["s"]
        parts.append(f"""fn ValueRewrite::{form.name}<A>(
    {{ {', '.join(xs)}: JSExpr<A> }},
    {{ host: Host }},
    {params},
) → ValueRewrite({form.variant}({', '.join(xs)}), host) {{
    ValueRewrite::mk({form.variant}({result}), λ S input s => {{
        ReadPair::{form.name}({', '.join(inputs)})
    }})
}}""")
        args = ", ".join(changes)
        ignore = ", ".join("_" for _ in changes)
        arms.append(f"        {form.variant}({ignore}) with ({args}) => ValueRewrite::{form.name}({args}).then(rewrite),")
    cases = "\n".join(arms)
    parts.append(f"""// Apply a local rewrite at every node, from the leaves to the root.
fn JSExpr::everywhere<A>(
    e: JSExpr<A>,
    host: Host,
    rewrite: ∀ x: JSExpr<A>, ValueRewrite(x, host),
) → ValueRewrite(e, host) {{
    match e {{
{cases}
    }}
}}""")
    return "\n\n".join(parts) + "\n"
