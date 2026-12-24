#!/usr/bin/env python3
"""Random ARM instructions, run one at a time, and everything that each of them changes.

    scripts/arm64/cases.py run [--count N] [--seed N] [--only TEXT] [--save FILE] [--by COMMAND]
    scripts/arm64/cases.py again FILE [--by COMMAND]
    scripts/arm64/cases.py compare FILE FILE
    scripts/arm64/cases.py show FILE [--only TEXT]

This is the tester for a model of ARM's 64-bit instructions. It is finished before there is a
model, so that nothing in it comes from one.

`run` makes N instructions from the list in forms.py, each with random registers, flags and
memory, and runs them in QEMU, or directly if this computer has an ARM processor. Then it
checks what follows from the text of an instruction alone: only what it names has changed, a
32-bit result has zeros above it, and after it comes the next instruction. `--save` keeps
the cases with their answers. `again` runs the cases of a file once more and compares: with
a file from a real processor it tests QEMU, and the other way round. `compare` does the same
for two files. A model is tested by writing its answers into such a file.

It needs Linux, `qemu-aarch64` and the GNU assembler for ARM. On Ubuntu:

    apt install qemu-user binutils-aarch64-linux-gnu

A file is JSON with one case on a line. Registers and flags are numbers in hexadecimal.
`after` is null if QEMU can't answer: it doesn't check that the stack pointer is a multiple of 16.
`before` has x0 to x30, sp, the flags (N, Z, C, V as 8, 4, 2, 1) and the FPSR. The instruction
is at START. `memory` and `vectors` are two numbers k and c: byte number i is k * i + c, for
the 1,024 bytes that end at END, and for v0 to v31 one after the other. Every other byte
from DATA on is 0. `after` has the new pc, and otherwise only what is different: registers,
flags, and pieces of memory by their address. `signal` stands there if the kernel stopped the
instruction: 4 for an unknown one, 7 for an address that isn't aligned, 11 for memory that
isn't there. `address` is what the kernel said about it, which nobody compares.
"""
import argparse
import collections
import gzip
import itertools
import json
import os
import platform
import random
import re
import shlex
import shutil
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import forms

# The layout of step.S.
CODE, DATA, REGION, WINDOW = 0x2A5C340000, 0x2A5C360000, 0x10000, 1024
START, END = CODE + 0x8000, DATA + REGION
STATE = struct.Struct("<31Q4Q2I512s1024s2Q")
FPSR = 0x0800009F               # the bits that it has
TOP = 1 << 64
SHARES = ["words", "loads and stores", "words", "loads and stores", "words", "branches"]
SIGNALS = {4: "unknown instruction", 7: "address not aligned", 11: "no such memory"}


# ## Making cases

def number(rng, width=64):
    """A number, often one near a border where something may go wrong."""
    pick = rng.randrange(8)
    if pick == 0:
        value = rng.choice([0, 1, 2, -1, -2])
    elif pick == 1:
        value = (1 << rng.choice([7, 8, 15, 16, 31, 32, 63, 64])) + rng.randint(-2, 2)
    elif pick == 2:
        value = rng.randint(-100, 100)
    elif pick == 3:
        value = ((1 << rng.randrange(1, 65)) - 1) << rng.randrange(64)
    elif pick == 4:
        value = 1 << rng.randrange(64)
    else:
        value = rng.getrandbits(64)
    return value % (1 << width)


EDGES = [0, 1, -1, 1 << 63, (1 << 63) - 1, 1 << 31, (1 << 31) - 1, (1 << 32) - 1]


def registers(rng):
    """31 numbers. Mistakes often hide where two of them fit together, such as the smallest number and
    -1 in a division. Numbers made one by one never do, so in half of the cases they are related."""
    pick = rng.randrange(4)
    if pick == 0:
        return [rng.choice(EDGES) % TOP for _ in range(31)]
    if pick == 1:
        a = number(rng)
        return [rng.choice([a, -a, ~a, a + 1, a - 1, ~a + 2]) % TOP for _ in range(31)]
    return [number(rng) for _ in range(31)]


def within(rng, low, high, step):
    pick = rng.randrange(8)
    if pick == 0:
        return rng.choice([low, high])
    if pick == 1 and low <= 0 <= high:
        return 0
    if pick == 2:
        return low + step * rng.randint(0, min(3, (high - low) // step))
    return low + step * rng.randint(0, (high - low) // step)


def mask(rng, width):
    """A constant that `and` can hold."""
    size = rng.choice([s for s in (2, 4, 8, 16, 32, 64) if s <= width])
    ones, turn = rng.randint(1, size - 1), rng.randrange(size)
    row = (1 << ones) - 1
    row = (row >> turn | row << size - turn) & (1 << size) - 1
    return sum(row << at for at in range(0, width, size))


def operand(rng, kind, wide):
    """The text for one `{name:kind}`."""
    if kind in ("r", "rs", "x", "xs", "w", "ws"):
        x = wide if kind[0] == "r" else kind[0] == "x"
        pick = rng.randrange(12)
        n = 31 if pick == 0 else rng.randrange(4 if pick < 3 else 31)        # sometimes few, so that two are the same
        if n == 31:
            return {"x": ("wzr", "xzr"), "s": ("wsp", "sp")}["s" if kind.endswith("s") else "x"][x]
        return f"{'x' if x else 'w'}{n}"
    if kind == "shift":
        return str(within(rng, 0, 63 if wide else 31, 1))
    if kind == "bits":
        return hex(mask(rng, 64 if wide else 32))
    if kind == "cond":
        return rng.choice(forms.CONDITIONS)
    if kind == "window":            # from START, in steps of 4
        return f".+{END - START - 4 * rng.randint(2, WINDOW // 4)}"
    if to := re.fullmatch(r"to(\d+)(?:/(\d+))?", kind):
        step, reach = int(to[2] or 4), 1 << int(to[1]) - 1
        near = min(reach, 0x7000 // step) if step <= 4 else reach
        while True:
            far = rng.randrange(6) == 0
            steps = within(rng, -reach, reach - 1, 1) if far else rng.randint(-near, near - 1)
            if steps or step != 4:              # a jump to itself never ends
                return f".{steps * step:+d}"
    low, high, step = re.fullmatch(r"(-?\d+)\.\.(-?\d+)(?:/(\d+))?", kind).groups()
    return str(within(rng, int(low), int(high), int(step or 1)))


def instruction(rng, form):
    """The text of one, with registers that the architecture allows together."""
    while True:
        wide = rng.random() < 0.6
        text = re.sub(r"<([^>]*)>", lambda m: rng.choice(m[1].split("|")), form)
        names = {}

        def fill(m):
            names[m[1]] = operand(rng, m[2], wide)
            return names[m[1]]
        text = re.sub(r"\{(\w+):([^}]*)\}", fill, text)
        number_of = {k: v[1:] for k, v in names.items() if k in ("t", "t2", "n", "m") and v[1:].isdigit()}
        if "[" in text:
            back = "]!" in text or "], " in text
            if back and number_of.get("n") in (number_of.get("t", "-"), number_of.get("t2", "-")):
                continue                        # writing both back: unpredictable
            if forms.loads(text) and "t2" in names and names["t"] == names["t2"]:
                continue                        # two loads into one register: the same
            if number_of.get("n", "-") == number_of.get("m"):
                continue                        # allowed, but no address of ours comes out
        return text


ADDRESS = re.compile(r"\[(\w+)(?:, (?:#(-?\d+)|(\w+)(?:, (\w+)(?: #(\d+))?)?))?\]")


def address(text, x, sp):
    """Where a load or store goes, and the parts that its base register doesn't decide."""
    m = ADDRESS.search(text)
    if not m:
        return START + int(re.search(r"\.([+-]\d+)", text)[1]), 0
    base = sp if m[1] == "sp" else x[int(m[1][1:])]
    offset = int(m[2] or 0)
    if m[3]:
        index = 0 if m[3].endswith("zr") else x[int(m[3][1:])]
        if m[3][0] == "w":
            index %= 1 << 32
            if m[4] == "sxtw" and index >> 31:
                index -= 1 << 32
        offset = index << int(m[5] or 0)
    return (base + offset) % TOP, offset


def state(rng, text):
    """Registers, flags and memory for this instruction."""
    x = registers(rng)
    sp = rng.choice([END - 16 * rng.randint(1, WINDOW // 16), number(rng)])
    if forms.name(text) in ("br", "blr", "ret") and not text.endswith("zr"):
        to = CODE + 4 * rng.randrange(REGION // 4)
        pick = rng.randrange(10)
        to = to + rng.randint(1, 3) if pick == 0 else number(rng) if pick == 1 else to
        x[int(text.split()[1][1:])] = to + 4 if to == START else to
    if m := ADDRESS.search(text):
        size, end = forms.size(text), WINDOW
        if m[3] and not m[3].endswith("zr"):
            index = rng.choice([rng.randint(-64, 64), rng.randint(0, 64), number(rng)])
            above = rng.getrandbits(32) << 32 if m[3][0] == "w" else 0
            x[int(m[3][1:])] = (index % (1 << 32) | above) if m[3][0] == "w" else index % TOP
        pick = rng.randrange(20)
        at = end - size if pick == 0 else end - rng.randint(1, size) if pick == 1 else end + rng.randrange(64) if pick == 2 \
            else size * rng.randint(0, WINDOW // size - 1) if pick < 11 else rng.randint(0, WINDOW - size)
        to = (END - WINDOW + at - address(text, x, sp)[1]) % TOP
        if pick == 3:
            to = number(rng)
        if pick == 4 and m[1] != "sp":
            to = to % (1 << 56) | rng.getrandbits(8) << 56
        if m[1] == "sp":
            sp = to if pick == 4 else to & -16
            if pick > 4 and address(text, x, sp)[0] < END - WINDOW:
                sp += 16
        else:
            x[int(m[1][1:])] = to
    numbers = [[rng.randrange(256) | 1, rng.randrange(256)] for _ in range(2)]
    return {"x": x, "sp": sp, "flags": rng.randrange(16), "fpsr": rng.getrandbits(32) & FPSR, "memory": numbers[0], "vectors": numbers[1]}


def tool(name):
    for one in (f"aarch64-linux-gnu-{name}", name if platform.machine() == "aarch64" else None):
        if one and shutil.which(one):
            return one
    sys.exit(f"no aarch64-linux-gnu-{name} here. On Ubuntu: apt install binutils-aarch64-linux-gnu")


def assemble(source, into, link=()):
    """The bytes of the instructions in `source`, or the program if `into` names it."""
    base = into or os.path.join(tempfile.mkdtemp(), "code")
    done = subprocess.run([tool("as"), "-march=armv8-a", "-o", base + ".o", "-"], input=source, text=True, capture_output=True)
    if done.returncode:
        sys.exit("the assembler refuses:\n" + done.stderr[:2000])
    subprocess.run([tool("ld"), "-o", base, base + ".o", *link], check=True, capture_output=True)
    if into:
        return None
    subprocess.run([tool("objcopy"), "-O", "binary", "-j", ".text", base, base + ".bin"], check=True)
    with open(base + ".bin", "rb") as f:
        data = f.read()
    shutil.rmtree(os.path.dirname(base))
    return data


def encode(texts):
    data = assemble(".text\n" + "\n".join(texts) + "\n", None, [f"-Ttext={CODE:#x}", "-e", "0"])
    if len(data) != 4 * len(texts):
        sys.exit(f"{len(texts)} instructions became {len(data)} bytes")
    return list(struct.unpack(f"<{len(texts)}I", data))


def make(count, seed, only=None):
    """The cases. In each group of the list, every form comes equally often."""
    rng = random.Random(seed)
    groups = {name: [f for f in group if not only or re.search(only, f)] for name, group in forms.FORMS.items()}
    turns = [itertools.cycle(groups[name]) for name in SHARES if groups[name]]
    if not turns:
        sys.exit(f"no form in the list has {only!r}")
    texts = [instruction(rng, next(turns[i % len(turns)])) for i in range(count)]
    return [{"text": text, "code": code, "before": state(rng, text)} for text, code in zip(texts, encode(texts))]


# ## Running them

def pattern(numbers, size):
    k, c = numbers
    return bytes((k * i + c) & 255 for i in range(256)) * (size // 256)


def runner(by=None):
    if by:
        return shlex.split(by)
    if platform.machine() == "aarch64":
        return []
    if not shutil.which("qemu-aarch64"):
        sys.exit("no qemu-aarch64 here. On Ubuntu: apt install qemu-user")
    return ["qemu-aarch64"]


def who(by):
    """What runs the instructions, for the head of a file."""
    if not by:
        with open("/proc/cpuinfo") as f:
            parts = sorted({line.split(":")[1].strip() for line in f if line.startswith(("CPU implementer", "CPU part"))})
        return f"processor {' '.join(parts)}"
    version = subprocess.run([by[0], "--version"], capture_output=True, text=True).stdout.splitlines()
    return " ".join([version[0] if version else by[0], *by[1:]])


def run(cases, by):
    """Adds `after` to each case, or None if the answer would be wrong: QEMU 8.2 lets a program use a
    stack pointer that isn't a multiple of 16, and Linux on a processor stops it."""
    with tempfile.TemporaryDirectory() as d:
        with open(os.path.join(HERE, "step.S")) as f:
            # Not at 0x400000, where programs usually are: random jumps would go there.
            assemble(f.read(), os.path.join(d, "step"), [f"-Ttext-segment={CODE + (1 << 32):#x}"])
        for first in range(0, len(cases), 2000):
            some = cases[first:first + 2000]
            with open(os.path.join(d, "in"), "wb") as f:
                for case in some:
                    b = case["before"]
                    f.write(STATE.pack(*b["x"], b["sp"], START, b["flags"] << 28, b["fpsr"], case["code"], 0,
                                       pattern(b["vectors"], 512), pattern(b["memory"], WINDOW), 0, 0))
            with open(os.path.join(d, "in"), "rb") as f:
                try:
                    done = subprocess.run([*by, os.path.join(d, "step")], stdin=f, capture_output=True, timeout=120)
                except subprocess.TimeoutExpired:
                    sys.exit(f"one of the cases {first} to {first + len(some) - 1} doesn't end")
            if done.returncode or len(done.stdout) != STATE.size * len(some):
                sys.exit(f"step.S ended with {done.returncode} in the cases from {first} on\n{done.stderr.decode()}")
            for case, seen in zip(some, STATE.iter_unpack(done.stdout)):
                case["after"] = difference(case["before"], seen)
                if by and "[sp" in case["text"] and case["before"]["sp"] % 16:
                    case["after"] = None


def difference(before, seen):
    """What is different after the instruction. The pc is always there."""
    x, (sp, pc, flags, fp) = seen[:31], seen[31:35]
    code, signal, vectors, memory, at, stray = seen[35:]
    out = {"pc": pc}
    out.update({f"x{i}": new for i, (old, new) in enumerate(zip(before["x"], x)) if old != new})
    for name, old, new in [("sp", before["sp"], sp), ("flags", before["flags"], flags >> 28), ("fpsr", before["fpsr"], fp & 0xFFFFFFFF), ("fpcr", 0, fp >> 32)]:
        if old != new:
            out[name] = new
    old = pattern(before["vectors"], 512)
    if old != vectors:
        out.update({f"v{i}": vectors[16 * i:16 * i + 16].hex() for i in range(32) if old[16 * i:16 * i + 16] != vectors[16 * i:16 * i + 16]})
    old = pattern(before["memory"], WINDOW)
    if old != memory:
        changed = [i for i in range(WINDOW) if old[i] != memory[i]]
        pieces = []
        for i in changed:
            if pieces and pieces[-1][1] == i:
                pieces[-1][1] = i + 1
            else:
                pieces.append([i, i + 1])
        out["memory"] = {f"{END - WINDOW + a:x}": memory[a:b].hex() for a, b in pieces}
    if stray:
        out["elsewhere"] = stray
    if signal:
        out["signal"], out["address"] = signal, at
    return out


# ## Checking

def laws(case):
    """What is wrong with the answer, by the text of the instruction alone."""
    text, before, after = case["text"], case["before"], case["after"]
    if after is None:
        return []
    wrong, stopped = [], after.get("signal")
    allowed = forms.writes(text)
    if stopped and not forms.jumps(text):
        allowed = set()                 # it can start again, so nothing is lost
    whole = {("sp" if r == "wsp" else "x" + r[1:] if r[0] == "w" else r): r[0] == "w" for r in allowed}
    if stopped == 4:
        wrong.append("it is unknown, but everything in the list exists")
    for key, value in after.items():
        if re.fullmatch(r"x\d+|sp", key):
            if key not in whole:
                wrong.append(f"{key} has changed")
            elif whole[key] and value >> 32:
                wrong.append(f"{key} isn't 0 above a 32-bit result")
        elif re.fullmatch(r"v\d+|fpsr|fpcr|elsewhere", key):
            wrong.append(f"{key} has changed")
    if "flags" in after and (forms.name(text) not in forms.SETS_FLAGS or stopped):
        wrong.append("the flags have changed")
    if "memory" in after:
        to, size = address(text, before["x"], before["sp"])[0] if forms.stores(text) else 0, forms.size(text)
        if ADDRESS.search(text) and "], #" in text:
            to = before["sp"] if ADDRESS.search(text)[1] == "sp" else before["x"][int(ADDRESS.search(text)[1][1:])]
        if not to >> 55 & 1:
            to %= 1 << 56               # Linux lets a program have anything in the top byte
        if any(not to <= int(at, 16) or int(at, 16) + len(new) // 2 > to + size for at, new in after["memory"].items()):
            wrong.append("memory has changed that it doesn't name")
    if not forms.jumps(text) and after["pc"] != START + (0 if stopped else 4):
        wrong.append(f"it went on at {after['pc']:x}")
    return wrong


def judged(case):
    """The answer without what is left open: a store that is stopped may have stored a part."""
    after = {k: v for k, v in case["after"].items() if k != "address"}
    if "signal" in after:
        after.pop("memory", None)
    return after


def differences(ours, theirs):
    """The cases that two runs answer differently, with what is different."""
    if [(c["code"], c["before"]) for c in ours] != [(c["code"], c["before"]) for c in theirs]:
        sys.exit("the two have different cases")
    out = []
    for a, b in zip(ours, theirs):
        if a["after"] is None or b["after"] is None:
            continue
        one, two = judged(a), judged(b)
        if one != two:
            out.append((a, {k: (one.get(k, "as before"), two.get(k, "as before")) for k in sorted(one.keys() | two.keys()) if one.get(k) != two.get(k)}))
    return out


# ## Files

def hexed(value, back=False):
    """Numbers as hexadecimal text, and back."""
    if value is None:
        return None
    if isinstance(value, dict):
        return {k: v if k in ("memory", "vectors", "signal", "elsewhere") or re.fullmatch(r"v\d+", k) else hexed(v, back) for k, v in value.items()}
    if isinstance(value, list):
        return [hexed(v, back) for v in value]
    return int(value, 16) if back else f"{value:x}"


def opened(path, mode):
    return gzip.open(path, mode + "t") if path.endswith(".gz") else open(path, mode)


def save(path, by, cases):
    with opened(path, "w") as f:
        f.write('{"by": %s, "START": "%x", "DATA": "%x", "END": "%x", "cases": [\n' % (json.dumps(by), START, DATA, END))
        f.write(",\n".join(json.dumps({"text": c["text"], "code": f"{c['code']:08x}", "before": hexed(c["before"]), "after": hexed(c["after"])}) for c in cases))
        f.write("\n]}\n")


def load(path):
    with opened(path, "r") as f:
        kept = json.load(f)
    for case in kept["cases"]:
        case.update(code=int(case["code"], 16), before=hexed(case["before"], True), after=hexed(case["after"], True))
    return kept["by"], kept["cases"]


# ## What is printed

def shown(value, key=""):
    if key == "flags" and isinstance(value, int):
        return "".join(name if value >> 3 - i & 1 else "-" for i, name in enumerate("NZCV"))
    return SIGNALS.get(value, value) if key == "signal" else f"{value:#x}" if isinstance(value, int) else str(value)


def describe(case):
    before, after = case["before"], case["after"]
    named = sorted({"x" + r[1:] for r in re.findall(r"\b[xw]\d+\b", case["text"])}, key=lambda r: int(r[1:]))
    has = [f"{r} = {shown(before['x'][int(r[1:])])}" for r in named] + ([f"sp = {shown(before['sp'])}"] if "sp" in case["text"] else [])
    gives = ["not answered"] if after is None else [f"{k} = {shown(v, k)}" for k, v in after.items()]
    return f"{case['text']}    ({case['code']:08x})\n    before: {', '.join([*has, 'flags = ' + shown(before['flags'], 'flags')])}\n    after:  {', '.join(gives)}"


def report(cases, by):
    print(f"{len(cases)} cases, {len({forms.name(c['text']) for c in cases})} kinds of instructions, run by {by}")
    ends = collections.Counter("not answered" if c["after"] is None else SIGNALS.get(c["after"].get("signal"), "ran") for c in cases)
    print("  " + ", ".join(f"{n} {what}" for what, n in ends.most_common()))
    bad = [(c, wrong) for c in cases if (wrong := laws(c))]
    for case, wrong in bad[:10]:
        print(f"\nThis can't be right: {'; '.join(wrong)}\n  {describe(case)}")
    print(f"  {len(cases) - len(bad)} change only what they name" + (f", and {len(bad)} DON'T" if bad else ""))
    return bool(bad)


def report_differences(cases, others, ours, theirs):
    found = differences(cases, others)
    both = sum(a["after"] is not None and b["after"] is not None for a, b in zip(cases, others))
    for case, what in found[:10]:
        print(describe(case))
        for key, (one, two) in what.items():
            print(f"    {key}: {shown(one, key)} by {ours}, {shown(two, key)} by {theirs}")
    if found:
        kinds = collections.Counter(forms.name(c["text"]) for c, _ in found)
        print("by instruction: " + ", ".join(f"{k} {n}" for k, n in kinds.most_common()))
    print(f"{len(cases)} cases, {both} answered by both, {len(found)} of them differently ({ours}, {theirs})")
    return bool(found)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    s = p.add_subparsers(dest="what", required=True)
    a = s.add_parser("run", help="make cases, run and check them")
    a.add_argument("--count", type=int, default=100000)
    a.add_argument("--seed", type=int, default=1)
    a.add_argument("--save", metavar="FILE")
    b = s.add_parser("again", help="run the cases of a file again, and compare")
    b.add_argument("file")
    for q in (a, b):
        q.add_argument("--by", metavar="COMMAND", help="what runs ARM programs, for example 'qemu-aarch64 -cpu cortex-a53'")
    c = s.add_parser("compare", help="compare two files with the same cases")
    c.add_argument("file")
    c.add_argument("other")
    d = s.add_parser("show", help="print the cases of a file")
    d.add_argument("file")
    for q in (a, d):
        q.add_argument("--only", metavar="TEXT", help="only forms of instructions that match this")
    o = p.parse_args()
    if o.what == "run":
        by = runner(o.by)
        cases = make(o.count, o.seed, o.only)
        run(cases, by)
        if o.save:
            save(o.save, who(by), cases)
        return report(cases, who(by))
    name, cases = load(o.file)
    if o.what == "show":
        print("\n".join(describe(c) for c in cases if not o.only or re.search(o.only, c["text"])))
        return False
    if o.what == "again":
        by = runner(o.by)
        new = [{k: v for k, v in c.items() if k != "after"} for c in cases]
        run(new, by)
        return report_differences(cases, new, name, who(by))
    other, theirs = load(o.other)
    return report_differences(cases, theirs, name, other)


if __name__ == "__main__":
    sys.exit(main())
