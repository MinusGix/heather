"""Every recording of a processor in the tests of SequentAI/x86-hol, as cases for observe.py.

There are three sources, and all of them are read as data:

    tests/x86*Cases*Script.sml       what one processor did, written as HOL terms (`scripts`)
    tests/stateless-observations     the raw output of their harness on three processors (`stateless`)
    tests/x87-observations           the raw output of their x87 probe on five processors (`probes`)

The raw stateless files hold no inputs. They have a hash over the CPUID words, the input and
the output of each case. The inputs come from the scripts, and only an input whose hash is right is
used. The x87 probe is a C program, tests/x87_probe.c. `probes` has its assembly blocks again as
bytes, and compares what they wrote to memory with what the probe printed.

A processor is called by its product name, such as `epyc7763`, if its CPUID words are known.
The scripts of the older kinds, and those for x87 and MMX, don't name theirs. tests/fp_cases.py
speaks of an AMD EPYC 9V74, so they run as `zen4`, with all that AMD may have.

The programs that `probes` puts together are those of tests/x87_probe.c in x86-hol. Copyright (c)
2026, Sequent Inc. BSD 3-Clause License, with its text in lib/x86/NOTICE.
"""
import glob
import hashlib
import os
import re
import struct
from collections import namedtuple

from observe import FIRST_VECTOR

CODE, DATA, STACK = 0x100000, 0x200000, 0x300000
ENTRY, RETURN = CODE + 0x100, STACK + 0xFF8
# Kinds of fault by the names of x86-hol, as `Observe::faultKind` counts them. 116 is #MF.
FAULTS = {"Fetch": 1, "Load": 2, "Store": 3, "Divide": 4, "Alignment": 5, "Unsupported": 6}
X87_FAULT = 116
# The same by the names that their harness prints.
RAW_FAULTS = {"fetch": 1, "load": 2, "store": 3, "divide": 4, "alignment": 5, "unsupported": 6, "simd": 6, "x87": X87_FAULT}
SCRIPTS = ["Exec", "Fp", "Avx", "Gather", "AvxFp", "Fma", "F16c", "X87", "X87Slice5", "Mmx", "StatelessLegacy", "StatelessVex", "StatelessSha"]
KINDS = SCRIPTS + ["stateless raw", "x87 probe"]
# Kinds that are about one family of instructions. objdump doesn't know all of their encodings.
ONE_FAMILY = {"X87": "x87", "X87Slice5": "x87", "x87 probe": "x87", "Mmx": "MMX"}
# The chips of lib/x86/Chip/Chip.hthr by the CPUID signature without the stepping, and the names of the parts.
CHIPS = {0x606A: "iceLake", 0xC06F: "emeraldRapids", 0xA06D: "graniteRapids", 0xA00F1: "zen3", 0xA10F1: "zen4", 0xB00F2: "zen5"}
# In these cases an x87 instruction raises an exception that is not masked, and the FWAIT after it faults.
# `render_x87_state` in tests/generate_exec.py checks that the processor faulted at the FWAIT with just this
# flag, and then writes the state from before the first instruction instead, as their model stops there.
RAISED = {"FDIV raises unmasked divide-by-zero before FWAIT": 4, "FMUL raises unmasked exact underflow before FWAIT": 16,
          "FADD raises unmasked precision before FWAIT": 32, "FCOM raises unmasked invalid": 1, "FUCOMI raises unmasked stack underflow": 1,
          "FUCOMIP raises unmasked denormal before FWAIT": 2, "FISTP raises unmasked invalid before FWAIT": 1,
          "FRNDINT raises unmasked precision": 32, "FXTRACT raises unmasked divide-by-zero": 4, "FPREM raises unmasked invalid for a zero divisor": 1}


# --- HOL terms

Term = namedtuple("Term", "head args")
TOKEN = re.compile(r"\s*(?:(0x[0-9a-fA-F]+|\d+)w?|(\w+)|(<\||\|>|:=|\S))")


def term(text):
    """A HOL term: numbers and words as int, lists as list, tuples as tuple, without inner brackets on
    the right, `bytes_of_num` as bytes, and anything applied as Term."""
    tokens = [int(m[1], 0) if m[1] else m[2] or m[3] for m in TOKEN.finditer(text.strip())]
    tokens.append(None)
    i = 0

    def items(end, separator):
        nonlocal i
        out = []
        while tokens[i] != end:
            out.append(applied())
            if tokens[i] == separator:
                i += 1
            elif tokens[i] != end:
                raise SystemExit(f"{tokens[i]!r} where {end!r} should be")
        i += 1
        return out

    def atom():
        nonlocal i
        x = tokens[i]
        i += 1
        if x == "(":
            out = items(")", ",")
            if len(out) == 1:
                return out[0]
            return (*out[:-1], *out[-1]) if isinstance(out[-1], tuple) and not isinstance(out[-1], Term) else tuple(out)
        if x == "[":
            return items("]", ";")
        if x == "<|":
            return Term("record", items("|>", ";"))
        return x if isinstance(x, int) else Term(x, [])

    def applied():
        nonlocal i
        first = atom()
        if tokens[i] == ":=":
            i += 1
            return Term(first.head, [applied()])
        args = []
        while tokens[i] not in (")", "]", "|>", ",", ";", ":=", None):
            args.append(atom())
        if not args:
            return first
        if first.head == "bytes_of_num":
            return args[1].to_bytes(args[0], "little")
        return Term(first.head, args)
    out = applied()
    if tokens[i] is not None:
        raise SystemExit(f"{tokens[i]!r} after the end of a HOL term")
    return out


def definitions(path):
    """The name, identifier and term of each case in a script."""
    with open(path, encoding="utf-8") as f:
        text = f.read()
    found = re.findall(r"\(\* ([^\n]*?) \*\)\nDefinition (\w+)_def\[nocompute\]:\n\s*\w+ : [^=]*? =\s*(.*?)\nEnd", text, re.S)
    if len(found) != text.count("_def[nocompute]:"):
        raise SystemExit(f"{path} has definitions that are written otherwise")
    return found


# --- cases for observe.py

def access(p):
    return sum(n for n, x in zip((4, 2, 1), p.args) if x.head == "T")


def pages(entry, code, data, ret, data_access=6, stack_access=6):
    return [(CODE, 5, 0xCC, [(entry, code)] if entry < DATA else []), (DATA, data_access, 0, [(DATA, data)] if data else []),
            (STACK, stack_access, 0, [(RETURN, ret.to_bytes(8, "little"))])]


def content(page):
    """The 4096 bytes of a page."""
    base, _, fill, runs = page
    out = bytearray([fill]) * 4096
    for a, b in runs:
        out[a - base:a - base + len(b)] = b
    return bytes(out)


def written(before, data, stack):
    """What changed in the memory that was recorded, the start of the data page and the end of the
    stack page, in pieces of 16 bytes. The rest is expected to be as before."""
    out = []
    for page, start, now in ((before[1], DATA, data), (before[2], STACK + 0x1000 - len(stack), stack)):
        was = content(page)[start - page[0]:]
        out += [(start + i, bytes(now[i:i + 16])) for i in range(0, len(now), 16) if bytes(now[i:i + 16]) != was[i:i + 16][:len(now) - i]]
    return out


def scope(flags, mxcsr, wide, bases, others=False):
    return {"flags": flags, "mxcsr": mxcsr, "vec_bits": 256 if wide else 128, "vecs": 16, "bases": bases, "others": others}


# Places in `Observe::view` with the scopes above, for an x87 state.
STACK_REGS = FIRST_VECTOR + 16 + 8
TAGS, STATUS, CONTROL = STACK_REGS + 8, STACK_REGS + 9, STACK_REGS + 10


def looks(gpr=(), rip=None, flags=None, mxcsr=None, vec=(), x87=None, status=0xFFFF):
    """What was seen, as (place, bits that were not seen, value). `x87` has the registers, control, status and tags."""
    out = [(i, 0, v) for i, v in enumerate(gpr)] + [(i, 0, v) for i, v in ((16, rip), (17, flags), (18, mxcsr)) if v is not None]
    out += [(FIRST_VECTOR + i, 0, v) for i, v in enumerate(vec)]
    if x87:
        st, control, word, tags = x87
        out += [(STACK_REGS + i, 0, v) for i, v in enumerate(st)] + [(TAGS, 0, tags), (STATUS, 0xFFFF & ~status, word & status), (CONTROL, 0, control)]
    return out


def scripted(family, name, ident, t, as_written):
    """A case from a script. The five last parts of the term are the same in each family.

    `as_written` keeps the state that x86-hol wrote down for a fault, also where that is not what the
    processor did but the start of the case."""
    *front, code, start, outcome, data_after, stack_after = t
    entry, gpr, xmm, flags, data, ret, data_access, stack_access = start
    code, data, reached = bytes(code), bytes(data), outcome.head == "Reached"
    mxcsr, mxcsr_after, avx, avx_after, x87, x87_after, status, stop = 0x1F80, None, None, None, None, None, 0, None
    if family in ("StatelessSha", "X87Slice5"):
        front = front[1:]               # what kind of processor it was
    if family in ("X87Slice5", "Mmx"):
        mxcsr_after, *front = front
    if family in ("X87", "X87Slice5", "Mmx"):
        x87, x87_after, status, stop, mxcsr = front
        # Of these only X87 has the state at a fault.
        x87_after = x87_after if reached or family == "X87" else None
        mxcsr_after = mxcsr if family == "X87" else mxcsr_after if reached else None
    else:
        if len(front) in (2, 4) and isinstance(front[0], int):
            mxcsr, mxcsr_after, *front = front
        if front:
            avx, avx_after = front[0], front[1].args[0] if front[1].args else None
            # Here `render_avx_fp` writes down the MXCSR of the start if the case faulted.
            if not reached and not as_written:
                mxcsr_after = None
    wide = avx is not None
    ymmh, fs, gs = avx or ([0] * 16, 0, 0)
    vec = [x | y << 128 for x, y in zip(xmm, ymmh)]
    st, control, word, tags = x87 or ([0] * 8, 0x37F, 0, 0)
    before = pages(entry, code, data, ret, access(data_access), access(stack_access))
    out = {"name": name, "id": ident, "kind": family, "bytes": code, "chip": "zen4", "processor": "zen4", "leaves": [], "answers": [],
           "loaded": {"gpr": gpr, "rip": entry, "flags": flags, "mxcsr": mxcsr, "fs": fs, "gs": gs, "x87": [*st, tags, word, control], "mask": [0], "vec": vec,
                      "pages": before},
           "regs": {}, "memory": written(before, data_after, stack_after),
           "stop": None, "fault": 0 if reached else FAULTS[outcome.args[0].head],
           "scope": scope(outcome.args[4] if reached else 0, mxcsr_after is not None, wide, wide and family != "StatelessVex")}
    if x87:
        out["scope"]["others"] = True
        if out["fault"] == FAULTS["Unsupported"]:
            out["fault"] = X87_FAULT        # their generator refuses any other fault here
        if name in RAISED and not reached and not as_written:
            raised = ~control & 0x3F
            out["looks"] = looks(rip=entry + len(code) - 1, mxcsr=mxcsr_after) + [(STATUS, 0xFFFF & ~raised, RAISED[name])]
        elif reached:
            rip, gpr_after, xmm_after, flags_after, mask = outcome.args
            out["looks"] = looks(gpr_after, rip, flags_after & mask, mxcsr_after, xmm_after, x87_after, status)
        else:
            out["looks"] = looks(rip=stop, mxcsr=mxcsr_after, x87=x87_after, status=status)
        return out
    if mxcsr_after is not None:
        out["regs"][18] = mxcsr_after
    if reached:
        rip, gpr_after, xmm_after, flags_after, mask = outcome.args
        ymmh_after, fs_after, gs_after = avx_after or ([0] * 16, 0, 0)
        out["stop"] = []
        out["regs"].update(changes(out, rip, gpr_after, flags_after, [x | y << 128 for x, y in zip(xmm_after, ymmh_after)], fs_after, gs_after))
    return out


def changes(c, rip, gpr, flags, vec, fs, gs):
    """The registers that a case changed, for `Seen.regs`."""
    l, s = c["loaded"], c["scope"]
    out = {i: v for i, v in enumerate(gpr) if v != l["gpr"][i]}
    out[16] = rip
    if (flags ^ l["flags"]) & s["flags"]:
        out[17] = flags & s["flags"]
    if s["bases"]:
        out.update({i: v for i, k, v in ((19, "fs", fs), (20, "gs", gs)) if v != l[k]})
    out.update({FIRST_VECTOR + i: v for i, v in enumerate(vec) if v != l["vec"][i]})
    return out


# --- the raw stateless files

# What a case can need, as their harness counts it: SHA, GFNI, VAES, VPCLMULQDQ and AVX-VNNI.
FEATURES = [1 << 6, 1 << 7, 1 << 8, 1 << 9, 1 << 10]
# The flags that a case has. None of these instructions leaves one undefined.
ALL_FLAGS = 0xCD5


class Processor:
    """A processor by the first lines of a raw file."""
    def __init__(self, lines):
        self.model = lines[1].removeprefix("CPU model ").strip()
        words = {k: int(v, 16) for k, v in re.findall(r"([\d.]+\.e[a-d]x) (\w+)", lines[3])}
        part = re.search(r"EPYC (\w+)|Xeon\(R\) (?:Platinum )?(\w+)", self.model, re.I)
        self.name = f"epyc{part[1]}" if part[1] else f"xeon{part[2]}"
        self.chip = CHIPS[words["1.eax"] >> 4]
        self.leaves = [(int(leaf), sub, reg, words[key]) for key, leaf, sub, reg in
                       (("1.ecx", 1, 0, 2), ("1.edx", 1, 0, 3), ("7.0.ebx", 7, 0, 1), ("7.0.ecx", 7, 0, 2), ("7.0.edx", 7, 0, 3), ("7.1.eax", 7, 1, 0), ("7.1.edx", 7, 1, 3)) if words[key]]

    def ran(self, c, **more):
        return dict(c, chip=self.chip, processor=self.name, leaves=self.leaves, **more)


def payload(c, required):
    """What the hash of a case covers before the outcome: what `native_case_payload` in
    tests/native_exec.py sends to the harness for a case with no x87 state, and how much is recorded."""
    l, wide = c["loaded"], c["scope"]["vec_bits"] == 256
    data = sum(len(b) for _, b in l["pages"][1][3])

    def protection(p):
        return (p[1] >> 2 & 1) | (p[1] & 2) | (p[1] & 1) << 2
    image = struct.pack("<7I", 0x37F, 0, 0xFFFF, 0, 0, 0, 0) + bytes(80)
    return b"".join((*map(content, l["pages"]), struct.pack("<16Q", *l["gpr"]), struct.pack("<QQII", l["flags"], l["rip"], *map(protection, l["pages"][1:])),
                     b"".join((v % 2 ** 128).to_bytes(16, "little") for v in l["vec"]), struct.pack("<II", l["mxcsr"], required),
                     b"".join((v >> 128).to_bytes(16, "little") for v in l["vec"]), struct.pack("<QQ", 0, 0), image, struct.pack("<IQ", 0, wide),
                     struct.pack("<IIII", len(c["bytes"]), ALL_FLAGS, data, 8)))


def stateless(tests, scripts):
    """The cases of the raw files, and the first processor that ran each of the scripts' cases."""
    inputs, first = [c for c in scripts if c["kind"].startswith("Stateless")], {}
    out, sent = [], [(c, payload(c, f)) for c in inputs for f in FEATURES]
    for path in sorted(glob.glob(os.path.join(tests, "stateless-observations", "*.txt"))):
        with open(path) as f:
            lines = f.read().split("\n")[:-1]
        cpu = Processor(lines[:5])
        begun = [(c, hashlib.sha256("\n".join(lines[:5]).encode() + b"\n" + p)) for c, p in sent]
        for n, line in enumerate(lines[5:], 6):
            digest, text = line.split(" ", 1)
            fits = []
            for c, h in begun:
                h = h.copy()
                h.update(text.encode())
                if h.hexdigest() == digest:
                    fits.append(c)
            if not fits:
                raise SystemExit(f"{path}:{n} belongs to no case of the scripts")
            if text.startswith("skip "):
                continue                # the processor doesn't have the instruction
            for c in fits:              # two if their scripts have what each vendor does
                if "(" not in c["name"] or lines[0].split()[-1] in c["name"]:
                    first.setdefault(c["id"], cpu)
            out.append(raw(cpu.ran(fits[0]), f"{cpu.name} line {n}", text))
    return out, first


def raw(c, ident, text):
    """The case with what this line of the harness says."""
    how, *words, mxcsr, data, stack = text.split()
    c = dict(c, id=ident, kind="stateless raw", name=re.sub(r" \((Authentic|Genuine)\w+\)", "", c["name"]), regs={18: int(mxcsr, 16)}, memory=written(c["loaded"]["pages"], bytes.fromhex(data), bytes.fromhex(stack)))
    c["scope"] = scope(ALL_FLAGS, True, c["scope"]["vec_bits"] == 256, False)
    if how == "fault":
        return dict(c, stop=None, fault=RAW_FAULTS[words[0]])
    rip, *gpr, flags = (int(x, 16) for x in words[:18])
    vec = [int(x, 16) for x in words[18:34]]
    if len(words) == 52:                # and the upper halves, with bases that were not set
        vec = [x | int(y, 16) << 128 for x, y in zip(vec, words[34:50])]
    c["regs"].update(changes(c, rip, gpr, flags, vec, 0, 0))
    return dict(c, stop=[], fault=0)


# --- the raw files of the x87 probe

class Program:
    """A block of assembly with its operands in the data page. They are addressed from RSI."""
    def __init__(self):
        self.code, self.data, self.where, self.free, self.seen, self.rdi, self.trap = b"", {}, {}, DATA, [], 0, 0

    def room(self, name, content):
        """Memory with this content at the start. What becomes of it was not seen, unless `see` says so."""
        self.where[name], self.data[name] = self.free, bytes(content)
        self.free += (len(content) + 15) & ~15

    def add(self, text):
        """Instructions, separated by semicolons, as bytes or as `opcode /digit operand`."""
        for x in text.split(";"):
            if m := re.fullmatch(r"\s*([0-9a-f ]+) /(\d) (\w+)(?:\+(\d+))?(?: ([0-9a-f]+))?\s*", x):
                self.code += bytes.fromhex(m[1]) + bytes([0x86 | int(m[2]) << 3]) + struct.pack("<i", self.where[m[3]] - DATA + int(m[4] or 0)) + bytes.fromhex(m[5] or "")
            else:
                self.code += bytes.fromhex(x)

    def see(self, name, value, at=0):
        self.seen.append((self.where[name] + at, bytes(value)))

    def case(self, cpu, name, ident):
        hidden = bytearray(b"?" * (self.free - DATA))
        for a, b in self.seen:
            hidden[a - DATA:a - DATA + len(b)] = b"." * len(b)
        runs = [(DATA + m.start(), m.end() - m.start()) for m in re.finditer(rb"\?+", hidden)]
        gpr = [0] * 16
        gpr[4], gpr[6], gpr[7] = RETURN, DATA, self.rdi
        layout = pages(ENTRY, self.code, b"", 0)
        layout[1][3].extend((self.where[n], b) for n, b in self.data.items())
        return cpu.ran({"name": name, "id": ident, "kind": "x87 probe", "bytes": self.code, "answers": [],
                        "loaded": {"gpr": gpr, "rip": ENTRY, "flags": 0, "mxcsr": 0x1F80, "fs": 0, "gs": 0, "x87": [0] * 10 + [0x37F], "mask": [0], "vec": [0], "pages": layout},
                        "scope": scope(0, False, False, False, True), "looks": [], "regs": {}, "memory": self.seen, "unseen": runs, "stop": None, "fault": {0: 0, 16: X87_FAULT}[self.trap]})


# Names for opcodes that the probe uses, with their digit.
FXSAVE, FXSAVE64, FXRSTOR, FXRSTOR64 = "0fae /0", "480fae /0", "0fae /1", "480fae /1"
FNSTENV, FLDENV, FNSAVE, FRSTOR, FNSTCW, FNSTSW = "d9 /6", "d9 /4", "dd /6", "dd /4", "d9 /7", "dd /7"
FNINIT, EMMS, FWAIT = "dbe3", "0f77", "9b"
CONVERSIONS = {"cvtpi2ps mem": "0f2a /0 input", "cvtpi2ps mm2": "0f2ac2", "cvtpi2pd mem": "660f2a /0 input", "cvtpi2pd mm2": "660f2ac2", "fwait": FWAIT}
FUNCTIONS = {"fsin": "d9fe", "fcos": "d9ff", "fsincos": "d9fb", "fptan": "d9f2", "fpatan": "d9f3", "f2xm1": "d9f0", "fyl2x": "d9f1", "fyl2xp1": "d9f9", "fprem": "d9f8", "fprem1": "d9f5"}


def half(text):
    return int(text, 16).to_bytes(2, "little")


def program(rooms, text, seen):
    """A program from the content of its memory, its instructions and what they wrote."""
    p = Program()
    for name, content in rooms.items():
        p.room(name, content)
    p.add(text)
    for name, value, *at in seen:
        p.see(name, value, *at)
    return p


def mismatched_tags(seed, line):
    """`mismatched_tags`, with instructions in place of the C code that changes the tags."""
    m = re.fullmatch(r"fldenv mismatch original=(\w+) loaded=(\w+) read=(\w+) fsw=(\w+)", line)
    return program({"seed": seed, "env": bytes(28), "again": bytes(28), "original": bytes(2)},
                   f"{FXRSTOR64} seed; {FNSTENV} env; 668b /0 env+8; 6689 /0 original; 66253ff0; 660d4002; 6689 /0 env+8; {FLDENV} env; {FNSTENV} again; {FNINIT}",
                   [("original", half(m[1])), ("env", half(m[2]), 8), ("again", half(m[3]), 8), ("again", half(m[4]), 4)])


def mmx_write(seed, line, registers, saved):
    m = re.fullmatch(r"movq rax,mm0 value=(\w+) top=(\d) ftw=(\w+) legacy_top=(\d) legacy_ftw=(\w+)", line)
    # The probe prints only TOP of the two status words. FNSAVE shows after EMMS that the rest is 0.
    status = [(int(top) << 11).to_bytes(2, "little") for top in (m[2], m[4])]
    return program({"seed": seed, "after": bytes(512), "env": bytes(28), "emptied": bytes(108)},
                   f"48b8{int(m[1], 16).to_bytes(8, 'little').hex()}; {FXRSTOR64} seed; 480f6ec0; {FXSAVE64} after; {FNSTENV} env; {EMMS}; {FNSAVE} emptied; {FNINIT}",
                   [("after", status[0], 2), ("env", status[1], 4), ("after", bytes.fromhex(m[3]), 4), ("env", half(m[5]), 8), ("after", registers, 32), ("emptied", saved)])


def masked_pointers(seed, name, before, env_before, after, env_after):
    p = Program()
    for room, content in (("seed", seed), ("before", b"\xA5" * 512), ("env_before", b"\xA5" * 28), ("after", b"\xA5" * 512), ("env_after", b"\xA5" * 28),
                          ("operand", struct.pack("<f", {"fadds one": 1, "fdivs zero": 0}[name]))):
        p.room(room, content)
    p.rdi = p.where["operand"]
    p.add(f"{FNINIT}; {FXRSTOR64} seed; {FXSAVE64} before; {FNSTENV} env_before; 488d0500000000")
    ip = ENTRY + len(p.code)
    p.add(f"{'d807' if name == 'fadds one' else 'd837'}; {FXSAVE64} after; {FNSTENV} env_after; {FNINIT}")
    p.see("before", before)
    p.see("env_before", env_before)
    for room, text, status, opcode, size, places, was in (("after", after, 2, 6, 8, (8, 16), before), ("env_after", env_after, 4, 18, 4, (12, 20), env_before)):
        m = re.search(r"fsw=(\w+) fop=(\w+) fip=(\S+) fdp=(\S+)$", text)
        p.see(room, half(m[1]), status)
        p.see(room, half(m[2]), opcode)
        for value, at, address in ((m[3], places[0], ip), (m[4], places[1], p.rdi)):
            known = {"address": address.to_bytes(8, "little"), "prior": was[at:at + size], "zero": bytes(8), "unwritten": b"\xA5" * 8}
            p.see(room, (known[value] if value in known else int(value.removeprefix("other:"), 16).to_bytes(8, "little"))[:size], at)
    return p


def conversion(seed, line):
    m = re.fullmatch(r"(.+) pending=\d trap=(\d+)(?: top=(\d) fcw=(\w+) fsw=(\w+) ftw=(\w+) xmm0=(\w+))?", line)
    p = program({"seed": seed, "input": struct.pack("<ii", -3, 9), "out": bytes(512)}, f"{FXRSTOR64} seed; {CONVERSIONS[m[1]]}; {FXSAVE64} out; {FNINIT}",
                [("out", bytes(512))] if int(m[2]) else [("out", half(m[4]) + half(m[5]) + bytes.fromhex(m[6])), ("out", bytes.fromhex(m[7]), 160)])
    p.trap = int(m[2])
    return p


# The probe has the following programs in one function each. They don't depend on each other, as it
# loads the seed or `reset_image` before each. A case starts with the state of `reset_image`, so nothing
# here has to load that.

def fx_images(seed, found):
    """`found` has the bytes that the probe printed, by the name on each line."""
    blank = b"\xA5" * 512
    for name, save in (("fxsave", FXSAVE), ("fxsave64", FXSAVE64)):
        yield name.upper(), program({"seed": seed, "out": blank}, f"{FXRSTOR64} seed; {save} out; {FNINIT}", [("out", found[name])])
    for name, load, image in (("fxrstor", FXRSTOR, found["fxrstor input"]), ("fxrstor64", FXRSTOR64, seed)):
        yield name.upper(), program({"image": image, "out": blank, "env": bytes(28)}, f"{load} image; {FXSAVE64} out; {FNSTENV} env; {FNINIT}",
                                    [("out", found[f"{name} then fxsave64"]), ("env", found[f"{name} then fnstenv"])])


def legacy_images(seed, narrow, found):
    o, begin = "66" if narrow else "", f"{FXRSTOR64} seed"
    env, state, words = found["fnstenv"], found["fnsave"], [b"".join(map(half, re.findall(r"=(\w+)", found[x]))) for x in ("after fnstenv", "after fnsave")]
    yield "FNSTENV", program({"seed": seed, "env": bytes(28), "words": bytes(4)}, f"{begin}; {o}{FNSTENV} env; {FNSTCW} words; {FNSTSW} words+2; {FNINIT}", [("env", env), ("words", words[0])])
    yield "FLDENV", program({"seed": seed, "env": env, "out": bytes(512), "again": bytes(28)}, f"{begin}; {FNINIT}; {o}{FLDENV} env; {FXSAVE64} out; {o}{FNSTENV} again; {FNINIT}",
                            [("out", found["fldenv then fxsave64"]), ("again", found["fldenv then fnstenv"])])
    yield "FNSAVE", program({"seed": seed, "state": bytes(108), "env": bytes(28)}, f"{begin}; {o}{FNSAVE} state; {FNSTENV} env; {FNINIT}",
                            [("state", state)] + [("env", words[1][2 * i:2 * i + 2], 4 * i) for i in range(3)])
    yield "FRSTOR", program({"state": state, "out": bytes(512), "again": bytes(108)}, f"{o}{FRSTOR} state; {FXSAVE64} out; {o}{FNSAVE} again; {FNINIT}",
                            [("out", found["frstor then fxsave64"]), ("again", found["frstor then fnsave"])])


def function(line):
    m = re.fullmatch(r"(\w+) x=(\w+)(?: y=(\w+))? fsw=(\w+) ftw=(\w+)(?: st0=(\w+))?(?: st1=(\w+))?", line)
    real = lambda x: int(x, 16).to_bytes(10, "little")
    load = "db /5 y; db /5 x" if m[3] else "db /5 x"
    return program({"x": real(m[2]), "y": real(m[3] or "0"), "out": bytes(512)}, f"{FNINIT}; {load}; {FUNCTIONS[m[1]]}; {FXSAVE64} out; {FNINIT}",
                   [("out", half(m[4]) + bytes.fromhex(m[5]), 2)] + [("out", real(x), 32 + 16 * i) for i, x in enumerate(m.groups()[5:]) if x])


def probes(tests):
    """The programs of tests/x87_probe.c. Each line of a raw file is used, or this stops."""
    out = []
    for path in sorted(glob.glob(os.path.join(tests, "x87-observations", "*.txt"))):
        with open(path) as f:
            lines = f.read().split("\n")[:-1]
        cpu, at = Processor(lines), 7
        seeds = [bytes.fromhex(x.split()[-1]) for x in lines if x.startswith("fxrstor64 input ")]
        seed = seeds[0]

        def take(start):
            """The next line, which starts so, without that."""
            nonlocal at
            if not lines[at].startswith(start):
                raise SystemExit(f"{path}:{at + 1} should start with {start!r}")
            at += 1
            return lines[at - 1].removeprefix(start).strip()

        def dumps(names):
            return {x: bytes.fromhex(take(x + " ")) for x in names}

        def add(name, program):
            out.append(program.case(cpu, name, f"{cpu.name} line {at}"))
        if not all(x.startswith("CPU") for x in lines[:7]):
            raise SystemExit(f"{path} starts otherwise")
        add("FLDENV of tags that do not fit", mismatched_tags(seed, "fldenv" + " " + take("fldenv")))
        line = "movq rax,mm0 " + take("movq rax,mm0 ")
        add("MOVQ to MM0, then EMMS", mmx_write(seed, line, *dumps(("movq then fxsave64 registers", "movq then emms then fnsave")).values()))
        for name in ("fadds one", "fdivs zero"):
            take(name)
            before = dumps(("masked fxsave64 baseline", "masked fnstenv baseline")).values()
            add(f"x87 pointers after {name}", masked_pointers(seed, name, *before, take("masked fxsave64 "), take("masked fnstenv ")))
        for pending, seed in enumerate(seeds):
            take(f"images and conversions pending={pending}")
            take("fxrstor64 input ")
            for name in CONVERSIONS:
                add(f"{name}, pending={pending}", conversion(seed, f"{name} {take(name)}"))
            found = dumps(("fxsave", "fxsave64"))
            if int(take("mxcsr_mask="), 16) != int.from_bytes(found["fxsave64"][28:32], "little"):
                raise SystemExit(f"{path}:{at} is not what FXSAVE64 wrote")
            found.update(dumps(("fxrstor input", "fxrstor then fxsave64", "fxrstor then fnstenv", "fxrstor64 then fxsave64", "fxrstor64 then fnstenv")))
            for name, p in fx_images(seed, found):
                add(f"{name}, pending={pending}", p)
            for bits in (32, 16):
                take(f"legacy operand-size={bits}")
                found = dumps(("fnstenv",))
                found["after fnstenv"] = take("after fnstenv ")
                found.update(dumps(("fldenv then fxsave64", "fldenv then fnstenv", "fnsave")))
                found["after fnsave"] = take("after fnsave ")
                found.update(dumps(("frstor then fxsave64", "frstor then fnsave")))
                for name, p in legacy_images(seed, bits == 16, found):
                    add(f"{name} with {bits} bits, pending={pending}", p)
        while at < len(lines):
            line = take("")
            add(line.split(" fsw=")[0], function(line))
    return out


# --- all of them

def recordings(tree, as_written=False):
    """All cases of this checkout of x86-hol."""
    tests = os.path.join(tree, "tests")
    out = []
    for family in SCRIPTS:
        paths = sorted(glob.glob(os.path.join(tests, f"x86{family}Cases[0-9]*Script.sml")), key=lambda p: int(re.search(r"Cases(\d+)", p)[1]))
        if not paths:
            raise SystemExit(f"x86-hol has no {family} cases")
        out += [scripted(family, name, ident, term(body), as_written) for p in paths for name, ident, body in definitions(p)]
    known = {os.path.basename(p) for f in SCRIPTS for p in glob.glob(os.path.join(tests, f"x86{f}Cases[0-9]*Script.sml"))}
    if other := {os.path.basename(p) for p in glob.glob(os.path.join(tests, "x86*Cases[0-9]*Script.sml"))} - known:
        raise SystemExit(f"a new kind of case: {sorted(other)}")
    if missing := RAISED.keys() - {c["name"] for c in out if c["kind"] == "X87"}:
        raise SystemExit(f"no longer among the cases: {sorted(missing)}")
    more, first = stateless(tests, out)
    more += probes(tests)
    cpus = {c["processor"]: c for c in more}
    seen = set()
    vendor = "epyc7763"
    for i, c in enumerate(out):
        if c["kind"].startswith("Stateless"):
            out[i] = first[c["id"]].ran(c)
        elif c["kind"] == "X87Slice5":
            # `recorded_cases` in tests/x87_slice5.py has all from an EPYC 7763, and then those of a
            # Xeon 8370C that are different. The first of these has a name and an input again.
            key = c["name"], repr(c["loaded"])
            if key in seen:
                vendor = "xeon8370C"
            seen.add(key)
            out[i] = dict(c, **{k: cpus[vendor][k] for k in ("chip", "processor", "leaves")})
    return out + more
