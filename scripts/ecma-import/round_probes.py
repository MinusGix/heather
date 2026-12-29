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
        return "NotANumber"
    sign = bit(bool(bits & SIGN))
    biased, fraction = divmod(bits & (SIGN - 1), 1 << 52)
    if biased == 2047:
        return f"Infinity({sign})"
    mant = fraction + (1 << 52 if biased else 0)
    return f"Digits({sign}, {mant}, {max(0, biased - 1)})"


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
            yield f"1.{k * 5**53 + offset:053}"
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


def proof_file(inputs, spaces, observed, policies=()):
    lines = ["import round_observations;", "", "namespace NumericProbe {"]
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
            subject = f"possible(text_{i}, {fields(answer)})"
            if answer in (a, b):
                side = "Inl" if answer == a else "Inr"
                lines.extend([f"    theorem match_{i}_{j}: {subject} {{",
                              f"        apply possible_iff(text_{i}, {fields(answer)}).mpr;",
                              f"        rw(pair_{i});", f"        {side}(Refl())", "    }"])
            else:
                lines.extend([f"    theorem mismatch_{i}_{j}: ¬({subject}) {{",
                              "        λ witness => {",
                              f"            have bad := possible_iff(text_{i}, {fields(answer)}).mp(witness);",
                              f"            rw(pair_{i}) in bad;",
                              f"            have lo: ({fields(a)}: JSNumber::Fields) ≠ {fields(answer)} := by decide;",
                              f"            have hi: ({fields(b)}: JSNumber::Fields) ≠ {fields(answer)} := by decide;",
                              "            match bad { Inl(eq) => lo(eq), Inr(eq) => hi(eq) }",
                              "        }", "    }"])
    for j, answers in enumerate(policies, 1):
        names = ", ".join(f"text_{i}" for i, b in ambiguous if answers[i - 1] == b)
        lines.extend([f"    fn policy_{j}(c: NumericText::Coefficient) → NumericText::Direction {{",
                      f"        listed(c, [{names}])", "    }"])
        for i, _ in ambiguous:
            lines.extend([f"    theorem joint_{j}_{i}: JSNumber::fields(text_{i}.to_number(policy_{j})) =",
                          f"        {fields(answers[i - 1])} {{ Refl() }}"])
    return "\n".join(lines + ["}", ""])


def prove(inputs, spaces, observed, policies):
    OUT.mkdir(parents=True, exist_ok=True)
    path, wire = OUT / "round.hthr", OUT / "round.k1"
    path.write_text(proof_file(inputs, spaces, observed, policies), encoding="utf-8")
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
    policies = list(dict.fromkeys(tuple(answers) for answers in results.values()
                    if all(v in pair for v, pair in zip(answers, choices, strict=True))))
    prove(inputs, spaces, observed, policies)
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
        policy = "" if counts["miss"] else f" with policy_{policies.index(tuple(answers)) + 1}"
        print(f"{engine}: {len(inputs) - counts['miss']}/{len(inputs)} observations agree{policy} "
              f"({counts['truncate']} truncate, {counts['increment']} increment)")
        misses += counts["miss"]
    return misses
