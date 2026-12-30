"""Binary64 proposals using integer division only. Check them in Heather before scoring."""
from collections import Counter
import os
import subprocess

from numeric_probes import BASED, DECIMAL, Case, corpus
from probe_results import OUT, bit, check
from source import ROOT, TARGET

SIGN = 1 << 63
INF = 2047 << 52
NAN = INF | (1 << 51)


def nearest(n, d):
    """Unsigned n/d. Carry into the next exponent, including into infinity."""
    if n == 0:
        return 0
    power = n.bit_length() - d.bit_length()
    if n << max(-power, 0) < d << max(power, 0):
        power -= 1
    if power > 1023:
        return INF
    unit = max(power - 52, -1074)
    d <<= max(unit, 0)
    q, r = divmod(n << max(-unit, 0), d)
    if 2 * r > d or (2 * r == d and q % 2):
        q += 1
    return ((unit + 1074) << 52) + q


def endpoints(text, spaces):
    s = text.strip("".join(map(chr, spaces)))
    if not s:
        return 0, 0
    if s in ("Infinity", "+Infinity", "-Infinity"):
        value = INF | (SIGN if s.startswith("-") else 0)
        return value, value
    if BASED.fullmatch(s):
        value = nearest(int(s, 0), 1)
        return value, value
    m = DECIMAL.fullmatch(s)
    if not m:
        return NAN, NAN
    sign, coefficient, scale, power = m.groups()
    sign = SIGN if sign == "-" else 0
    whole, _, fraction = coefficient.partition(".")
    exponent = int((scale or "") + (power or "0")) - len(fraction)
    digits = (whole + fraction).lstrip("0")
    if not digits:
        return sign, sign
    # Keep the decimal point fixed while cutting at 20 significant
    # digits. An all-zero discarded tail has no choice of increment.
    exponent += max(0, len(digits) - 20)
    mant = int(digits[:20])
    increase = int(any(d != "0" for d in digits[20:]))
    if exponent > 308:
        return sign | INF, sign | INF
    if exponent < -344:
        return sign, sign
    scale = 10 ** max(exponent, 0)
    denominator = 10 ** max(-exponent, 0)
    return sign | nearest(mant * scale, denominator), sign | nearest((mant + increase) * scale, denominator)


def decode(words):
    if (not isinstance(words, list) or len(words) != 2
            or any(type(w) is not int or not 0 <= w < 2**32 for w in words)):
        raise ValueError("expected two unsigned binary64 words")
    bits = words[0] << 32 | words[1]
    # ECMAScript collapses NaN payloads and signs into a single value.
    return NAN if bits & (SIGN - 1) > INF else bits


def fields(bits):
    if bits == NAN:
        return "JSNumber::Fields::NotANumber"
    sign = bit(bool(bits & SIGN))
    biased, fraction = divmod(bits & (SIGN - 1), 1 << 52)
    if biased == 2047:
        return f"JSNumber::Fields::Infinity({sign})"
    mant = fraction + (1 << 52 if biased else 0)
    return f"JSNumber::Fields::Digits({sign}, {mant}, {max(0, biased - 1)})"


def boundaries():
    yield from (
        "NaN", "0.1", "-0.1", "-0e99999999", "1e99999999", "-1e-99999999", "2.2250738585072014e-308",
        "2.225073858507201e-308", "1.7976931348623157e308", "1.7976931348623158e308", "1.7976931348623159e308",
        "1.00000000000000011102", "1.00000000000000011103", "0.99999999999999994449",
        "100000000000000011100000", "99999999999999999999999", "000000000000000000000000000000003.0000",
        "0x1fffffffffffff", "0x20000000000000", "0x20000000000001", "0x20000000000003",
        "0x1ffffffffffffffffffff", "0o400000000000000001", "0b1" + "0" * 52 + "1",
    )
    # One last-place decimal increment around the exact binary midpoints
    # 1 + 2^-53 and 1 + 3 * 2^-53. The two ties favour opposite directions.
    for k in (1, 3):
        for offset in (-1, 0, 1):
            digits = f"1{k * 5**53 + offset:053}"
            yield "1." + digits[1:]
            # Four other spellings of each magnitude must use the
            # same choice, even across opposite signs.
            yield f"{digits}e-53"
            yield f"0{digits}00e-55"
            yield f"0.{digits}0E+1"
            yield f"{digits[:17]}.{digits[17:]}e-16"
    for n in range(-4, 6):
        yield str((1 << 53) + n)
        yield str((1 << 64) + n)
        yield "2.47032822920623272" + str(n + 4) + "e-324"
    for power in (-401, -325, -324, -323, -308, -307, -16, -1, 0, 1, 22, 23, 307, 308, 309, 399, 400):
        for digit in (1, 2, 3, 5, 9):
            yield f"{digit}e{power}"


def suite():
    spaces, inputs = corpus()
    extra = [Case(prefix + text) for text in boundaries() for prefix in ("", "-") if not prefix or text[0].isdigit()]
    return spaces, list(dict.fromkeys(inputs + extra))


def coefficient(text, spaces):
    """Key for proposing a witness. Heather checks the actual parses."""
    m = DECIMAL.fullmatch(text.strip("".join(map(chr, spaces))))
    if m is None:
        raise ValueError(f"two distinct answers for a non-decimal: {text!r}")
    _, number, sign, power = m.groups()
    whole, _, fraction = number.partition(".")
    raw = (whole + fraction).lstrip("0")
    digits = raw.rstrip("0")
    exponent = int((sign or "") + (power or "0")) - len(fraction) + len(raw) - len(digits)
    return digits, exponent


def conflict(inputs, spaces, choices, answers):
    """Return one pair of incompatible observations, indexed from zero."""
    first = {}
    for i, (case, (a, b), actual) in enumerate(zip(inputs, choices, answers, strict=True)):
        if actual not in (a, b):
            return i, i
        if a != b:
            j, increment = first.setdefault(coefficient(case.text, spaces), (i, actual == b))
            if increment != (actual == b):
                return j, i
    return None


def proof_file(inputs, spaces, observed, policies=(), conflicts=()):
    lines = ["import policy_conflicts;", "", "namespace NumericProbe {"]
    ambiguous = []
    for i, (case, results) in enumerate(zip(inputs, observed, strict=True), 1):
        a, b = endpoints(case.text, spaces)
        lines.extend([f"    // {case}", f"    fn text_{i} → JSString {{ {case.string()} }}",
                      f"    theorem pair_{i}: alternatives(text_{i}) = ({fields(a)}, {fields(b)}) {{ Refl() }}"])
        if a == b:
            lines.extend([f"    theorem fixed_{i}(policy: NumericText::Policy):",
                          f"        JSNumber::fields(text_{i}.to_number(policy)) = {fields(a)}",
                          f"    {{ single_answer(text_{i}, {fields(a)}, pair_{i}, policy) }}"])
        else:
            ambiguous.append((i, b))
        for j, answer in enumerate(sorted(set(results)), 1):
            subject = f"Permits(text_{i}, {fields(answer)})"
            if answer in (a, b):
                side = "Inl" if answer == a else "Inr"
                lines.extend([f"    theorem match_{i}_{j}: {subject} {{",
                              f"        apply exact_fields(text_{i}, {fields(answer)}).mpr;",
                              f"        rw(pair_{i});", f"        {side}(Refl())", "    }"])
            else:
                lines.extend([f"    theorem mismatch_{i}_{j}: ¬({subject}) {{",
                              "        λ witness => {",
                              f"            have bad := exact_fields(text_{i}, {fields(answer)}).mp(witness);",
                              f"            rw(pair_{i}) in bad;",
                              f"            have lo: ({fields(a)}: JSNumber::Fields) ≠ {fields(answer)} := by decide;",
                              f"            have hi: ({fields(b)}: JSNumber::Fields) ≠ {fields(answer)} := by decide;",
                              "            match bad { Inl(eq) => lo(eq), Inr(eq) => hi(eq) }",
                              "        }", "    }"])
    for j, answers in enumerate(policies, 1):
        examples = {}
        for i, b in ambiguous:
            if answers[i - 1] == b:
                examples.setdefault(coefficient(inputs[i - 1].text, spaces), f"text_{i}")
        names = ", ".join(examples.values())
        lines.extend([f"    fn policy_{j}(c: NumericText::Coefficient) → NumericText::Direction {{",
                      f"        listed(c, [{names}])", "    }"])
        for i, _ in ambiguous:
            lines.extend([f"    theorem joint_{j}_{i}: JSNumber::fields(text_{i}.to_number(policy_{j})) =",
                          f"        {fields(answers[i - 1])} {{ Refl() }}"])
    for j, (i, a, k, b) in enumerate(conflicts, 1):
        left = f"Sample::mk(text_{i + 1}, {fields(a)})"
        right = f"Sample::mk(text_{k + 1}, {fields(b)})"
        lines.extend([f"    theorem conflict_{j}: ¬Compatible({left}, {right}) {{",
                      f"        incompatible({left}, {right}, Refl())", "    }"])
    return "\n".join(lines + ["}", ""])


def prove(inputs, spaces, observed, policies, conflicts):
    OUT.mkdir(parents=True, exist_ok=True)
    path, wire = OUT / "round.hthr", OUT / "round.k1"
    path.write_text(proof_file(inputs, spaces, observed, policies, conflicts), encoding="utf-8")
    run = check(path, wire)
    if run.returncode:
        raise ValueError(run.stdout[:1300])
    env = os.environ.copy()
    env.setdefault("CPU_SECONDS", "900")
    subprocess.run(["scripts/capped", TARGET / "release/heather", "replay", "--arena", "--json", wire],
                   cwd=ROOT, check=True, env=env)


def compare(inputs, spaces, results):
    if not results or not inputs or len(inputs) != len(set(inputs)):
        raise ValueError("expected distinct inputs and at least one engine")
    observed = list(zip(*results.values(), strict=True))
    choices = [endpoints(case.text, spaces) for case in inputs]
    problems = {engine: conflict(inputs, spaces, choices, answers) for engine, answers in results.items()}
    policies = list(dict.fromkeys(tuple(results[e]) for e, problem in problems.items() if problem is None))
    conflicts = []
    for engine, problem in problems.items():
        if problem is None:
            continue
        i, k = problem
        if i != k:
            conflicts.append((i, results[engine][i], k, results[engine][k]))
    prove(inputs, spaces, observed, policies, dict.fromkeys(conflicts))
    both = sum(a != b for a, b in choices)
    print(f"Arena checked {len(inputs)} pairs ({both} with two different answers).")
    misses = 0
    for engine, answers in results.items():
        counts = Counter()
        for case, (a, b), actual in zip(inputs, choices, answers, strict=True):
            if actual not in (a, b):
                counts["miss"] += 1
                print(f"  FAIL {case}: {actual:016x} outside {{{a:016x}, {b:016x}}}")
            elif a != b:
                counts["truncate" if actual == a else "increment"] += 1
        if problems[engine] is not None and not counts["miss"]:
            i, k = problems[engine]
            print(f"{engine}: all {len(inputs)} answers individually allowed, but no shared policy.")
            print(f"  FAIL {inputs[i]}: {answers[i]:016x} conflicts with {inputs[k]}: {answers[k]:016x}")
            misses += 1
            continue
        policy = "" if counts["miss"] else f" with policy_{policies.index(tuple(answers)) + 1}"
        print(f"{engine}: {len(inputs) - counts['miss']}/{len(inputs)} observations agree{policy} "
              f"({counts['truncate']} truncate, {counts['increment']} increment)")
        misses += counts["miss"]
    return misses
