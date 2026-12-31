"""Generate the local insertion decision for a parser-supplied boundary."""
from source import DIRECTORY

OUTPUT = DIRECTORY / "semicolon_rules.hthr"


def decisions(info, prefix=""):
    if info is None:
        raise ValueError("missing automatic semicolon insertion rules")
    terms = " || ".join(f"c == {code}" for code in info.terms)
    tests = {"newline": f"{prefix}separated(gap)", "brace": "brace", "loop": "(paren && loop_end)"}
    conditions = f" {info.alternatives} ".join(tests[tag] for tag in info.offending)
    return f"""namespace ASI {{
    fn {prefix}line(c: ℕ) → Bool {{
        {terms}
    }}

    fn {prefix}separated(gap: List<JSCodePoint>) → Bool {{
        match gap {{
            [] => false,
            [c, .._] with (rest) => {prefix}line(c.value) || rest,
        }}
    }}

    fn {prefix}required(site: Site, gap: List<JSCodePoint>) → Bool {{
        match site {{
            OffendingToken(brace, paren, loop_end) => {conditions},
            EndOfInput(complete) => if complete {{ false }} else {{ true }},
            RestrictedToken => {prefix}separated(gap),
            AllowedToken => false,
        }}
    }}

    fn {prefix}insert(site: Site, gap: List<JSCodePoint>, empty: Bool, header: Bool) → Bool {{
        if empty {info.exceptions} header {{ false }} else {{ {prefix}required(site, gap) }}
    }}
}}"""


def comparison(rule):
    from proof_groups import compare_group

    return compare_group(rule, decisions(rule.semicolons, "candidate_"))
