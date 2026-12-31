"""Small candidate predicates for conditional branches. Prove each on the decoded machine state."""

from k1 import require


def update(live, line):
    op, text = line["op"], line["text"]
    if op in ("cmp", "test"):
        left, right = text.split()[1].split(",")
        if op == "test" and left == right:
            live["operands"] = live[left], 0
        else:
            require(op == "cmp", "unexpected flag test")
            live["operands"] = live[left], int(right, 0)
    elif text == "dec ecx":
        live["ecx"] = "(x - 1)"
    elif op in ("add", "sub"):
        name, offset = text.split()[1].split(",")
        sign = 1 if op == "sub" else -1
        live[name] = f"({live[name]} - {sign * int(offset, 0) % (2 ** 32)})"
    elif op == "lea":
        reg, addr = text.split()[1].split(",")
        require(addr.startswith("[rcx-"), text)
        live[reg] = f'({live["ecx"]} - {int(addr[5:-1], 0)})'
    elif op == "shl":
        raise ValueError("expected to split off the shift range before execution")


def decision(live, op):
    left, number = live["operands"]
    right = f"bv({number}, 32)"
    return {
        "je": f"{left}.eq_bit({right})",
        "jne": f"! {left}.eq_bit({right})",
        "jle": f"! {right}.signed_lt_bit({left})",
        "jg": f"{right}.signed_lt_bit({left})",
        "jbe": f"! {right}.unsigned_lt_bit({left})",
        "ja": f"{right}.unsigned_lt_bit({left})",
    }[op]
