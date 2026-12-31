"""Select the exact libuv strscpy function and integer declarations in one expansion."""

import re

from k1 import require
from read import source_text

NAME = "uv__strscpy"


def ranges(data):
    def one(pat):
        hits = list(re.finditer(pat, data, re.M))
        require(len(hits) == 1, f"expected one match for {pat!r}, found {len(hits)}")
        return list(hits[0].span())

    alias = rb"^(?:__extension__ )?typedef [^;\n]+\b"
    sizes = [list(m.span()) for m in re.finditer(alias + rb"size_t;", data, re.M)]
    results = [list(m.span()) for m in re.finditer(alias + rb"(?:__)?ssize_t;", data, re.M)]
    error = one(rb"^typedef enum \{\s+UV_E2BIG\s*=[^,;{}]*,")
    body = one(rb"^ssize_t uv__strscpy\([^;{]*\) \{[^{}]*\}")
    require(sizes and results and all(hi <= body[0] for lo, hi in [*sizes, *results, error]),
            "missing declarations before uv__strscpy")
    return dict(sizes=sizes, results=results, error=error, body=body)


def source(data, spans, windows):
    parts = []

    def add(key, span):
        parts.append(source_text(key, data[slice(*span)]))
        return "Expanded::" + key

    def group(key):
        names = [add(f"{key}{i}", span) for i, span in enumerate(spans[key])]
        return "[" + ", ".join(names) + "]"

    sizes, results = group("sizes"), group("results")
    error = add("error", spans["error"])
    body = add("body", spans["body"])
    model, magnitude = ("llp64", 4093) if windows else ("lp64", 7)
    parts.append(f"""    fn err → u64 {{ 0 - {magnitude} }}

    fn input → Input {{
        Input::mk(DataModel::{model}, Header::mk({sizes}, {results}, {error}), b"{NAME}", {body})
    }}

    theorem parsed: input.read() = Some(program(err)) {{ Refl() }}""")
    return "\n\n".join(parts)
