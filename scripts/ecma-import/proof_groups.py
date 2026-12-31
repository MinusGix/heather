"""Compose edition proofs for a group of generated functions.

The candidate still calls its own helpers. Rewriting by their function
equalities avoids asking conversion to reduce two large computations under
binders. Even a multiply used helper needs only one proof. Parse only the
emitters' declaration layout here. Heather checks the body, type and proof.
"""
import re
from textwrap import dedent, indent


FUNCTION = re.compile(
    r"^( *)fn (\w+::)?candidate_(\w+)(<[\w, ]+>)?\(((?:[^()]|\([^()]*\))*)\) → [^\n{]+ \{\n(.*?)\n\1\}$",
    re.M | re.S,
)


def compare_group(rule, candidate):
    lemmas = {}

    def prove(match):
        space, owner, name, generic, args, body = match.groups("")
        left = f"{owner}candidate_{name}{generic}"
        right = f"{owner}{name}{generic}"
        lemma = f"{owner}compare_{name}"
        proof = "    Refl()"
        uses = dict.fromkeys(re.findall(r"(\w+::)?candidate_(\w+)", body))
        if uses:
            steps = []
            for prefix, dep in uses:
                if dep not in lemmas:
                    raise ValueError(f"{rule.label}: unknown helper {dep}")
                steps.append(lemmas[dep] if "::" in lemmas[dep] else prefix + lemmas[dep])
            params = " ".join(args.split()).rstrip(",")
            proof = f"""    have step := (Refl(): {left} = (λ ({params}) => {{
{indent(dedent(body), '        ')}
    }}));
    rw(step, {', '.join(steps)});
    Refl()"""
        if name in lemmas:
            raise ValueError(f"{rule.label}: repeated helper {name}")
        lemmas[name] = lemma
        equation = f"theorem {lemma}{generic}: {left} = {right} {{\n{proof}\n}}"
        return match[0] + "\n\n" + indent(equation, space)

    result, count = FUNCTION.subn(prove, candidate)
    if not count or count != len(re.findall(r"\bfn ", candidate)):
        raise ValueError(f"{rule.label}: incomplete group of comparison proofs")
    return f"// {rule.label}\n{result}"
