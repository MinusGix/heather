"""Select the exact libuv strscpy function and integer declarations in one expansion."""

import re

from k1 import require
from read import source_text

NAME = "uv__strscpy"


def typedefs(data):
    alias = rb"^(?:__extension__ )?typedef [^;\n]+\b"
    sizes = [list(m.span()) for m in re.finditer(alias + rb"size_t;", data, re.M)]
    results = [list(m.span()) for m in re.finditer(alias + rb"(?:__)?ssize_t;", data, re.M)]
    return sizes, results


def ranges(data):
    def one(pat):
        hits = list(re.finditer(pat, data, re.M))
        require(len(hits) == 1, f"expected one match for {pat!r}, found {len(hits)}")
        return list(hits[0].span())

    sizes, results = typedefs(data)
    error = one(rb"^typedef enum \{\s+UV_E2BIG\s*=[^,;{}]*,")
    body = one(rb"^ssize_t uv__strscpy\([^;{]*\) \{(?:[^{}]|\{[^{}]*\})*\}")
    prototypes = [list(m.span()) for m in re.finditer(
        rb"^[ \t]*(?:extern )?void [*][^;\n]*\bmemmove\s*\([^;\n]*\)\s*;", data[:body[0]], re.M)]
    require(len(prototypes) <= 1, "ambiguous memmove declaration")
    require(sizes and results and all(hi <= body[0] for lo, hi in [*sizes, *results, error]),
            "missing declarations before uv__strscpy")
    return dict(sizes=sizes, results=results, error=error, body=body, library=prototypes)


def revise(data, spans):
    """Scan to the first null before moving the prefix. Keep the original conditional return."""
    start, end = spans["body"]
    body = data[start:end]
    require(body.count(b"if ('\\0' == (d[i] = s[i]))") == body.count(b"d[--i]")
            == body.count(b"(ssize_t) i;") == 1, "unexpected copy loop")
    declaration = b""
    if not spans["library"]:
        require(not re.search(rb"\bmemmove\s*\(", data[:start]), "unrecognized memmove declaration")
        declaration = b"extern void *memmove(void *, const void *, size_t);\n"
    edited = body.replace(b"if ('\\0' == (d[i] = s[i]))", b"if ('\\0' == s[i]) {\n      memmove(d, s, i + 1);")
    edited = edited.replace(b"(ssize_t) i;", b"(ssize_t) i;\n    }")
    edited = edited.replace(b"d[--i]", b"memmove(d, s, i);\n  d[--i]")
    return data[:start] + declaration + edited + data[end:]


def source(data, spans, windows, *, edited=False, change=None):
    parts = []

    def add(key, span):
        text = data[slice(*span)]
        if change and change[0] == key:
            _, old, new = change
            require(old in text, f"missing {old!r} in {key}")
            text = text.replace(old, new, 1)
        parts.append(source_text(key, text))
        return "Expanded::" + key

    def group(key):
        names = [add(f"{key}{i}", span) for i, span in enumerate(spans[key])]
        return "[" + ", ".join(names) + "]"

    sizes, results = group("sizes"), group("results")
    error = add("error", spans["error"])
    body = add("body", spans["body"])
    require(not edited or spans["library"], "a memmove edit needs a prototype")
    prototype = "Some(" + add("prototype", spans["library"][0]) + ")" if spans["library"] else "None"
    program = "edit" if edited else "program"
    model, magnitude = ("llp64", 4093) if windows else ("lp64", 7)
    parts.append(f"""    fn err → u64 {{ 0 - {magnitude} }}

    fn input → Input {{
        Input::mk(DataModel::{model}, Header::mk({sizes}, {results}, {error}), b"{NAME}", {body}, {prototype})
    }}

    theorem parsed: input.read() = Some({program}(err)) {{ Refl() }}""")
    return "\n\n".join(parts)
