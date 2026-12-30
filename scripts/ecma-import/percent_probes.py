"""Arithmetic witnesses for percent-encoded bytes. Every use is checked."""
from unicode_probes import numbers


def byte_proofs(words, mode):
    if mode == "form":
        op, conditions = "form", "by decide, by decide"
    else:
        op, conditions = "c0", "by decide"
    for x in sorted(set(b"".join(words))):
        q, r = divmod(x, 16)
        if op == "c0":
            literal = 32 <= x < 127
        else:
            literal = x in b" *-._" or chr(x).isascii() and chr(x).isalnum()
        value = "+" if op == "form" and x == 32 else chr(x)
        text = value if literal else f"%{x:02X}"
        yield f"    theorem byte_{x:x}: URLBytes::{op}({x}) = {numbers(map(ord, text))} {{"
        if literal:
            yield "        Refl()"
        else:
            yield f"        URLBytes::escaped_{mode}({x}, {q}, {r}, {conditions}, by omega, by omega)"
        yield "    }"


def compose(data, name):
    proof = f"URLBytes::{name}_end"
    for x in reversed(data):
        proof = f"URLBytes::{name}_more(byte_{x:x}, {proof})"
    return proof
