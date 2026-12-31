"""Use a checked C predicate to specify and optionally characterize the common domain."""

from dataclasses import dataclass
from pathlib import Path


def options(cli, *, source=False):
    cli.add_argument("--when", type=Path, metavar="DIR",
                     help="require equal defined results whenever this checked scalar import returns nonzero")
    cli.add_argument("--exact", action="store_true",
                     help="also prove that --when accepts every input with a common defined result")
    cli.add_argument("--defined-at", nargs=2, metavar=("X", "Y"),
                     help="one admitted, defined input, default 0 0" + ("" if source else " (with --when)"))


@dataclass
class Condition:
    predicate: str
    facts: dict
    x: int
    y: int
    exact: bool

    def receipt(self):
        return dict(predicate=self.facts, defined_at=[self.x, self.y], exact=self.exact)

    def definitions(self):
        return self.predicate + f"""

    theorem tested: Total(Gate::input, Gate::tree) {{
        Total::mk(Gate::parsed, λ x y => by bv_decide)
    }}

    theorem admitted: Allowed(Gate::input) {{ Allowed::mk({self.x}, {self.y}, Refl()) }}"""

    @staticmethod
    def args(a, b, tree):
        return f"{a}::input, {a}::{tree}, {b}::input, {b}::{tree}, Gate::input, Gate::tree"

    def agreement(self, a, b, tree):
        args = self.args(a, b, tree)
        result = f"""    theorem included: Within({args}) {{
        Within::mk({a}::parsed, {b}::parsed, Refl(), Refl(), Refl(), tested, admitted,
            λ x y inside => Agree::mk(by bv_decide, by bv_decide, by bv_decide))
    }}"""
        if self.exact:
            result += f"""

    theorem exhaustive: Exact({args}) {{
        Exact::mk(included, λ x y h => {{
            have left := h.first;
            have right := h.second;
            have same := h.bits;
            by bv_decide
        }})
    }}"""
        return result

    def source(self):
        return self.agreement("Old", "New", "tree") + """

    theorem keeps(x, y: u32, permitted: Gate::input.permits(x, y) = true):
        Common(Old::input, New::input, x, y)
    {
        included.common(x, y, permitted)
    }"""

    def objects(self, i, a, b):
        module = b.split("::")[0]
        return f"""namespace C::Object::Scalar::Change{i} {{
{self.agreement(a, b, "definition")}

    theorem supplies: Conditional({module}::abi, {module}::object, {b}::features, {b}::code,
        {self.args(a, b, "definition")})
    {{
        Conditional::mk(included, {b}::accepted)
    }}
}}"""
