"""One proof about a single iteration suffices for an entire unsigned array fold."""

import re

from compile_commands import Unsupported
from contracts import Fold, subject
from read import numeral

NUMBER = r"0[xX][a-fA-F0-9]+|0|[1-9][0-9]*"
TOKEN = re.compile(rf"{NUMBER}|acc|x|[-+()*|^]|\s+")
PRECEDENCE = {"|": 1, "^": 2, "+": 3, "-": 3, "*": 4}
FNV1A = Fold("0xcbf29ce484222325", "(acc ^ x) * 0x100000001b3")


def number(text, width):
    if not re.fullmatch(NUMBER, text):
        raise Unsupported(f"expected an unsigned decimal or hexadecimal constant, got {text!r}")
    try:
        n = int(text, 0)
    except ValueError:
        raise Unsupported("could not represent this integer in a fold") from None
    if n >= 1 << width:
        raise Unsupported(f"{text} does not fit the {width}-bit accumulator")
    return n


def literal(text, width):
    return f"BitVec::of_nat({numeral(number(text, width))})"


def parse_step(text, width):
    """Parse only the mathematical claim. Every operand is an unsigned result-width word."""
    tokens = TOKEN.findall(text)
    if "".join(tokens) != text:
        raise Unsupported("fold steps accept acc, x, integers, parentheses and + - * ^ |")
    terms = [t for t in tokens if not t.isspace()]
    if len(terms) > 256:
        raise Unsupported("expected at most 256 tokens in a fold step")
    pos = 0

    def parse(minimum):
        nonlocal pos
        if pos >= len(terms):
            raise Unsupported("incomplete fold step")
        t = terms[pos]
        pos += 1
        if t == "(":
            value = parse(1)
            if pos >= len(terms) or terms[pos] != ")":
                raise Unsupported("missing closing parenthesis in fold step")
            pos += 1
        elif t in ("acc", "x"):
            value = t
        else:
            value = number(t, width)
        while pos < len(terms) and PRECEDENCE.get(terms[pos], 0) >= minimum:
            op = terms[pos]
            pos += 1
            right = parse(PRECEDENCE[op] + 1)
            value = (op, value, right)
        return value

    result = parse(1)
    if pos != len(terms):
        raise Unsupported(f"unexpected token {terms[pos]!r} in fold step")
    return result


def render(term, element, width):
    if isinstance(term, int):
        return f"BitVec::of_nat({numeral(term)})"
    if term == "acc":
        return term
    if term == "x":
        return term if element == width else f"x.resize({width})"
    op, a, b = term
    left, right = render(a, element, width), render(b, element, width)
    if op == "|":
        return f"({left}).bor({right})"
    return f"({left} {'⊕' if op == '^' else op} {right})"


def expression(text, element, width):
    return render(parse_step(text, width), element, width)


def verification(key, detail, definition):
    name = detail["function"]
    args, r = definition.arguments, definition.width
    if len(args) != 2 or args[0][0] != "array" or args[1] != ("word", 64) or args[0][1] > r:
        raise Unsupported("a fold needs a read-only array no wider than the result and a 64-bit length")
    w = args[0][1]
    if key == "fnv1a" and (w, r) != (8, 64):
        raise Unsupported("FNV-1a here is the 64-bit hash of an array of bytes")
    fold = FNV1A if key == "fnv1a" else key
    seed = literal(fold.seed.strip(), r)
    step = expression(fold.step, w, r)
    inputs = f"Subject::{name}, {w}, {r}, initial, combine"
    statement = f"Contract::Folds({inputs})"
    detail["contract"] = {
        "name": "fnv1a" if key == "fnv1a" else "fold", "statement": statement,
        "seed": fold.seed, "step": fold.step, "element_bits": w, "accumulator_bits": r,
        "rule": "examples/c/contract/folding.hthr", "theorem": "C::Candidate::verified",
    }
    declarations = [subject(detail), f"""    fn initial → u{r} {{ {seed} }}
    fn combine(acc: u{r}, x: u{w}) → u{r} {{ {step} }}

    theorem changed(xs: List<u{w}>, n, i: u64, acc: u{r}, x: u{w}, inst here: Tactic::Query::Found(xs.get(i.to_nat()), x)):
        Contract::Folds::Update(Imported::{name}.code, combine, xs, n, i, acc, x)
    {{
        c_assign_as(Imported::{name}, (xs, n, ()), (Some(acc), Some(i), ()), 3,
            combine(acc, x), {{ rw(combine); by ring }})
    }}

    theorem verified: {statement} {{
        Contract::Folds::from_steps({inputs}, Imported::{name}.code, Parsed::{name},
            λ xs n i acc x h => changed(xs, n, i, acc, x, here := h),
            λ _ _ => Refl(), λ _ _ _ _ => Refl(), λ _ _ _ _ => Refl(), λ _ _ _ => Refl())
    }}"""]
    imports = "import examples::c::contract::folding;\nimport std::tactic::arith::word;"
    if key == "fnv1a":
        # Also check the original Heather benchmark. The proof with its
        # large Nat literals is outside the reference-kernel selection.
        imports += "\nimport examples::c::contract::folds;"
        declarations.append(f"""    theorem benchmark: Contract::Mix(Subject::{name}) {{
        Contract::mix(Subject::{name}, Parsed::{name})
    }}""")
        detail["contract"]["arena_only"] = "C::Candidate::benchmark"
    return imports, declarations
