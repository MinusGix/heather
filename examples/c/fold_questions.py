"""Turn a question about a checked recurrence into a proof, including concrete disagreements."""

from dataclasses import dataclass
from itertools import product

from compile_commands import Unsupported
from fold_digits import OPS, Calculation, digits
from fold_proof import literal, number, parse_step, render

HEADER = """import self::loaded;
import examples::c::contract::revise;
import examples::c::digits::read;
import std::tactic::arith::word;
import std::core::bool;
import std::data::list::list;
import std::core::result;
import std::core::option;
"""


def candidate(term, acc, x, mask):
    """Suggest a witness using the claim grammar. Heather checks both results independently."""
    if isinstance(term, int):
        return term
    if term == "acc":
        return acc
    if term == "x":
        return x
    op, a, b = term
    return OPS[op](candidate(a, acc, x, mask), candidate(b, acc, x, mask)) & mask


@dataclass(frozen=True)
class Rule:
    seed: int
    step: object

    @staticmethod
    def parse(seed, step, bits):
        return Rule(number(seed.strip(), bits), parse_step(step, bits))

    def value(self, xs, r):
        acc = self.seed
        for x in xs:
            acc = candidate(self.step, acc, x, (1 << r) - 1)
        return acc

    def definitions(self, w, r):
        return f"""    fn start → u{r} {{ {literal(str(self.seed), r)} }}
    fn update(acc: u{r}, x: u{w}) → u{r} {{ {render(self.step, w, r)} }}"""


@dataclass(frozen=True)
class Context:
    name: str
    w: int
    r: int
    old: Rule

    def header(self):
        # Tie the formula from the receipt back to the theorem in the checked module.
        return HEADER + f"""
namespace C::Candidate::Previous {{
{self.old.definitions(self.w, self.r)}

    theorem known: Contract::Folds(Subject::{self.name}, {self.w}, {self.r}, start, update) {{
        verified
    }}
}}
"""

    def witness(self, new):
        for length in range(3):
            for xs in product(range(4), repeat=length):
                actual, proposed = (rule.value(xs, self.r) for rule in (self.old, new))
                if actual != proposed:
                    return dict(xs=list(xs), actual=actual, proposed=proposed)
        return None

    def buffer(self, line, index):
        seed, comma, step = line.partition(",")
        if not comma:
            raise Unsupported("give the seed and update separated by a comma")
        rule = Rule.parse(seed, step, self.r)
        ns = f"C::Candidate::Question{index}"
        body = f"\nnamespace {ns} {{\n{rule.definitions(self.w, self.r)}\n\n"
        prefix = "Contract::Folds"
        dst = f"Subject::{self.name}"
        w, r = self.w, self.r
        example = self.witness(rule)
        if example:
            xs = example["xs"]
            a, b = (digits(example[label], r // 4) for label in ("actual", "proposed"))
            values = f"{xs}, {len(xs)}, Digits::word({r}, {a}), Digits::word({r}, {b})"
            body += f"""    theorem counter: {prefix}::Refuted({dst}, start, update, {values}) {{
        {prefix}::refute(Previous::known, start, update, {values}, Refl(),
            {Calculation(w, r).fold(self.old, xs)},
            {Calculation(w, r).fold(rule, xs)},
            Digits::different({r}, {a}, {b}, Refl(), Refl(), Refl(), Refl(), Refl()))
    }}
}}
"""
            return body, ns + "::counter", example
        body += f"""    theorem same(acc: u{r}, x: u{w}): Previous::update(acc, x) = update(acc, x) {{
        rw(Previous::update, update);
        by ring
    }}

    theorem holds: {prefix}({dst}, {w}, {r}, start, update) {{
        {prefix}::revise(Previous::known, start, update, Refl(), same)
    }}
}}
"""
        return body, ns + "::holds", None
