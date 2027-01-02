"""Turn a question about a checked recurrence into a proof, including concrete disagreements."""

from dataclasses import dataclass
from itertools import product

from compile_commands import Unsupported
from fold_digits import OPS, Calculation, digits
from fold_proof import FOLD_IMPORTS, literal, number, parse_step, render
from function_proof import SOURCE_IMPORTS

IMPORTS = SOURCE_IMPORTS + FOLD_IMPORTS + "\n"
HEADER = IMPORTS + """import self::loaded;
import examples::c::contract::pair;
import examples::c::digits::read;
import std::core::bool;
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
        return self.compare(Rule.parse(seed, step, self.r), index)

    def compare(self, rule, index, *, replacement=False):
        ns = f"C::Candidate::Question{index}"
        body = f"\nnamespace {ns} {{\n{rule.definitions(self.w, self.r)}\n\n"
        prefix = "Contract::Folds"
        dst = f"Subject::{self.name}"
        w, r = self.w, self.r
        if replacement:
            other = f"C::Revision{index}"
            source = f"{other}::Subject::{self.name}"
            body += f"""    theorem checked: {prefix}({source}, {w}, {r}, start, update) {{
        {other}::verified
    }}

"""
            sources, args = f"{dst}, {source}", "Previous::known, checked"
        else:
            sources, args = f"{dst}, start, update", "Previous::known, start, update"
        example = self.witness(rule)
        if example:
            xs = example["xs"]
            a, b = (digits(example[label], r // 4) for label in ("actual", "proposed"))
            values = f"({xs}: List<u{w}>), {len(xs)}, Digits::word({r}, {a}), Digits::word({r}, {b})"
            claim = "Disagree" if replacement else "Refuted"
            apply = "disagree" if replacement else "refute"
            body += f"""    theorem counter: {prefix}::{claim}({sources}, {values}) {{
        {prefix}::{apply}({args}, {values}, Refl(),
            {Calculation(w, r).fold(self.old, xs)},
            {Calculation(w, r).fold(rule, xs)},
            Digits::different({r}, {a}, {b}, Refl(), Refl(), Refl(), Refl(), Refl()))
    }}
}}
"""
            return body, ns + "::counter", example
        if replacement:
            goal, apply = f"{prefix}::Agree({sources}, {w}, {r})", "agree"
        else:
            goal, apply = f"{prefix}({dst}, {w}, {r}, start, update)", "revise"
        body += f"""    theorem same(acc: u{r}, x: u{w}): Previous::update(acc, x) = update(acc, x) {{
        rw(Previous::update, update);
        by ring
    }}

    theorem holds: {goal} {{
        {prefix}::{apply}({args}, Refl(), same)
    }}
}}
"""
        return body, ns + "::holds", None
