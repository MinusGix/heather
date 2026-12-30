"""Read ToInt8 … ToUint32. Keep the exceptional conversion outside the pure arithmetic."""
import re

from references import Reader
from source import NUMBER_SIZES, PARAMETER
from structured import require

VAR = PARAMETER.pattern
ZERO = "*+0*<sub>𝔽</sub>"
GUARD = re.compile(rf"If ({VAR}) is not finite or \1 is either \*\+0\*<sub>𝔽</sub> or \*-0\*<sub>𝔽</sub>, "
                   rf"return {re.escape(ZERO)}\.")
TRUNCATE = re.compile(rf"Let ({VAR}) be truncate\(ℝ\(({VAR})\)\)\.")
MOD = re.compile(rf'Let ({VAR}) be ({VAR}) modulo 2<sup>([1-9][0-9]*)</sup>\.')
HIGH = re.compile(rf"If ({VAR}) ≥ 2<sup>([0-9]+)</sup>, return 𝔽\(\1 - 2<sup>([1-9][0-9]*)</sup>\)"
                  rf"(\.|; otherwise return 𝔽\(\1\)\.)")
RETURN = re.compile(rf"Return 𝔽\(({VAR})\)\.")


def reading(rule):
    r = Reader(rule)
    n = r.bind(f"? ToNumber({r.names['_argument_']})")
    require(r.match(GUARD) == (n,), "expected a finite, non-zero Number on fallthrough")
    z = r.bind(f"truncate(ℝ({n}))")
    step = r.take()
    if rule.name == "ToUint16":
        anchor = '[id="step-touint16-mod"] '
        require(step.startswith(anchor), "missing modulus referenced by the ToUint16 note")
        step = step[len(anchor):]
    residue = MOD.fullmatch(step)
    require(residue and residue[2] == z and residue[1] not in r.bound, "expected a new residue of the truncated value")
    word, width = residue[1], int(residue[3])
    require(width <= 53, "need an exact integral Number result")
    signed = False
    step = r.take()
    if branch := HIGH.fullmatch(step):
        require(branch[1] == word and int(branch[2]) + 1 == width == int(branch[3]), "inconsistent sign bit")
        signed = True
        # ES2025 put the fallthrough in the same numbered step.
        step = r.take() if branch[4] == "." else None
    if step is not None:
        if rule.name == "ToUint32":
            anchor = '[id="step-touint32-return"] '
            require(step.startswith(anchor), "missing return referenced by the ToUint32 note")
            step = step[len(anchor):]
        require(step == f"Return 𝔽({word}).", "expected the same residue on fallthrough")
    r.finish()
    return signed, width


def operation(rule):
    sign, width = reading(rule)
    name = NUMBER_SIZES[rule.name]
    return f"""fn JSNumber::{name}(n: JSNumber) → JSNumber {{ JSWord::narrow({str(sign).lower()}, {width}, n) }}

fn Calls::{name}<S>(vm: Calls<S>, symbol: ℕ, policy: NumericText::Policy, argument: Value) → Eval<S, JSNumber> {{
    vm.to_number(symbol, policy, argument).map(JSNumber::{name})
}}"""


def update(flow, text, path, catalog):
    """Only the guard justifies ℝ, and only the corresponding modulus justifies the high bit."""
    def bind(name, kind):
        require(name not in flow.declared, f"duplicate binding {name}")
        flow.declared[name] = kind

    def kind(name):
        return flow.fact(name, catalog)[0]

    if m := GUARD.fullmatch(text):
        require(kind(m[1]) == "Number", "expected a Number")
        flow.facts[m[1]] = "NonzeroFiniteNumber", flow.fact(m[1], catalog)[1] | {path}
    elif m := TRUNCATE.fullmatch(text):
        require(kind(m[2]) == "NonzeroFiniteNumber", "expected a finite Number after the guard")
        bind(m[1], "Integer")
    elif m := MOD.fullmatch(text):
        require(kind(m[2]) == "Integer", "expected a truncated mathematical integer")
        bind(m[1], f"Residue<{m[3]}>")
    elif m := HIGH.fullmatch(text):
        require(int(m[2]) + 1 == int(m[3]) and kind(m[1]) == f"Residue<{m[3]}>", "inconsistent residue width")
    elif m := RETURN.fullmatch(text):
        require(kind(m[1]).startswith("Residue<"), "expected a Number residue")
    else:
        return False
    return True
