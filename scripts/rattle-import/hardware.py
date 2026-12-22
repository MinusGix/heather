#!/usr/bin/env python3
"""Compare lib/x86 with this computer's processor on random instructions.

    hardware.py describe
    hardware.py run [--count N] [--seed N] [--open] [--spoil]
    hardware.py run --save FILE [--count N] [--seed N]
    hardware.py replay FILE [--part K/N] [--open] [--spoil]
    hardware.py replay FILE --keep OUT [--count N]

It needs Linux on x86-64, gcc and objdump, and these programs:

    cargo build --release -p heather-k1-cli
    cargo build --release -p heather-k1-arena --example evaluate

hardware.c runs each instruction in a process of its own with limits on time and
memory. Nothing needs privileges. The instructions come from the lists below,
which leave out system instructions, undocumented ones and those whose result
does not follow from the registers and memory. CPUID has to report every
feature that one needs. A sample starts from a random state, stops at an INT3 or
a fault, and everything is compared after it: all registers and flags, MXCSR,
the x87 and mask registers, memory, and the fault with its error code.

The model makes the same run in `Observe::differences` (lib/x86/Tests/Observe.hthr)
as the chip that `--chip` names, and Heather's kernel proves whether the outcome is
the same. `--save` keeps the samples in a file and `replay` judges those. `--open`
also counts the bits that the manual leaves open. `--spoil` changes one thing in
what was seen in each case, and then each must differ. `--keep` writes a sample as
a test file.
"""
import argparse
import collections
import gzip
import json
import os
import random
import re
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.dont_write_bytecode = True
import observe

CODE, DATA, FIXED, STACK = BASES = (0x100000, 0x200000, 0x201000, 0x300000)
START = CODE + 0x800
MACHINE = struct.Struct("<16Q4QIHHHHI2Q128s8Q2048s4Q16384s")
OUTCOME = struct.Struct("<3Q")
FLAGS = 0x202                  # always set: reserved bit 1, and IF
# RFLAGS without RF, which only the return from a handler and faults change.
FLAG_BITS = 0x3E7FD5
# From here on Linux tells user code that a page fault met a page that is there, whether or not it
# did, to hide its own page tables (`sanitize_error_code` in arch/x86/mm/fault.c).
KERNEL = 0x7FFFFFFFF000

# --- which instructions, and what CPUID must say for each

BITS = {"sse3": (1, 0, 2, 0), "pclmul": (1, 0, 2, 1), "ssse3": (1, 0, 2, 9), "fma": (1, 0, 2, 12), "cx16": (1, 0, 2, 13), "sse4.1": (1, 0, 2, 19),
        "sse4.2": (1, 0, 2, 20), "movbe": (1, 0, 2, 22), "popcnt": (1, 0, 2, 23), "aes": (1, 0, 2, 25), "avx": (1, 0, 2, 28), "f16c": (1, 0, 2, 29),
        "fsgsbase": (7, 0, 1, 0), "bmi1": (7, 0, 1, 3), "avx2": (7, 0, 1, 5), "bmi2": (7, 0, 1, 8), "avx512f": (7, 0, 1, 16), "avx512dq": (7, 0, 1, 17),
        "adx": (7, 0, 1, 19), "ifma": (7, 0, 1, 21), "avx512cd": (7, 0, 1, 28), "sha": (7, 0, 1, 29), "avx512bw": (7, 0, 1, 30), "avx512vl": (7, 0, 1, 31),
        "vbmi": (7, 0, 2, 1), "vbmi2": (7, 0, 2, 6), "gfni": (7, 0, 2, 8), "vaes": (7, 0, 2, 9), "vpclmul": (7, 0, 2, 10), "vnni": (7, 0, 2, 11),
        "bitalg": (7, 0, 2, 12), "vpopcntdq": (7, 0, 2, 14), "movdiri": (7, 0, 2, 27), "movdir64b": (7, 0, 2, 28), "fp16": (7, 0, 3, 23),
        "avxvnni": (7, 1, 0, 4), "bf16": (7, 1, 0, 5), "lahf": (0x80000001, 0, 2, 0), "lzcnt": (0x80000001, 0, 2, 5)}

P = r"(p[sd]|s[sd])"
# Names in each encoding, with the features that they need. The first line that fits counts, and a
# name on no line is never run. `-` marks names that need nothing beyond the first x86-64.
LEGACY = [
    ("-", r"adc|add|and|cmp|dec|inc|neg|not|or|sbb|sub|test|xor|mul|imul|div|idiv|(rc|ro|sa|sh)[lr]d?|bs[fr]|bt[crs]?|cl[cd]|cmc|st[cd]|set\w+|cmov\w+"
          r"|mov|movabs|movzx|movsxd?|movnti|lea|push|pushw|pop|popw|enterw?|leavew?|xlat|bswap|cbw|cwde|cdqe|cwd|cdq|cqo|nop|xadd|xchg|cmpxchg|cmpxchg8b"
          r"|pushfw?|j\w+|call|ret|loop\w*|cmps|lods|movs|scas|stos|[lms]fence|ldmxcsr|stmxcsr"),
    ("lahf", r"lahf|sahf"),
    ("cx16", r"cmpxchg16b"), ("movbe", r"movbe"), ("popcnt", r"popcnt"), ("sse4.2", r"crc32|pcmp[ei]str\w+|pcmpgtq"), ("fsgsbase", r"(rd|wr)[fg]sbase"),
    ("bmi1", r"tzcnt"), ("lzcnt", r"lzcnt"), ("adx", r"adcx|adox"), ("movdiri", r"movdiri"), ("movdir64b", r"movdir64b"),
    ("aes", r"aes(enc|dec)(last)?|aesimc|aeskeygenassist"), ("pclmul", r"pclmul\w+"), ("sha", r"sha(1|256)\w+"), ("gfni", r"gf2p8\w+"),
    ("sse3", r"addsub\w+|haddp[sd]|hsubp[sd]|movddup|movs[hl]dup|lddqu|fisttp"),
    ("ssse3", r"pabs[bwd]|phadd\w+|phsub\w+|pmaddubsw|pmulhrsw|pshufb|psign[bwd]|palignr"),
    ("sse4.1", r"blend\w+|dpp[sd]|extractps|insertps|movntdqa|mpsadbw|packusdw|pblend\w+|pcmpeqq|pextr[bdq]|phminposuw|pinsr[bdq]"
               r"|pmaxs[bd]|pmaxu[wd]|pmins[bd]|pminu[wd]|pmov[sz]x\w+|pmuldq|pmulld|ptest|rounds?[sdp]+"),
    ("-", rf"(add|sub|mul|div|sqrt|min|max){P}|(and|andn|or|xor)p[sd]|cmp\w*{P}|u?comis[sd]|rcp[ps]s|rsqrt[ps]s|cvt\w+|shufp[sd]|unpck[hl]p[sd]"
          r"|mova?p[sd]|movup[sd]|mov[sd]|movs[sd]|movdq[au]|movq2dq|movdq2q|movnt(dq|p[sd]|q)|mov[hl]p[sd]|movhlps|movlhps|movmskp[sd]|maskmov(dqu|q)|emms"
          r"|p(add|sub|and|andn|or|xor|cmp|avg|mull|mulh|mulu|madd|max|min|sad|sll|srl|sra|shuf|unpck|ack|movmsk|insrw|extrw)\w*|packss\w+|packuswb"),
    # The functions whose results the manual only bounds are left out: FSIN and the like.
    ("-", r"f(?!sin|cos|ptan|patan|2xm1|yl2x|xsave|xrstor|n?disi|n?eni|n?setpm|rstpm|emms).*"),
]
VEX = [
    ("bmi1", r"andn|bextr|bls\w+"), ("bmi2", r"bzhi|mulx|pdep|pext|rorx|s[ah][lr]x"), ("fma", r"vfn?m(add|sub)(add|sub)?(132|213|231)\w+"),
    ("f16c", r"vcvtp[hs]2p[hs]"), ("avxvnni", r"vpdpbusds?|vpdpwssds?"), ("gfni avx", r"vgf2p8\w+"),
    ("avx512bw", r"k\w+[dq]|kunpckwd"), ("avx512dq", r"k\w+b|kaddw|ktestw"), ("avx512f", r"k\w+w|kunpckbw"),
    ("avx2", r"vpgather\w+|vgather\w+|vpmaskmov\w+|vpbroadcast\w+|vbroadcasti128|v(extract|insert)i128|vperm2i128|vperm[dqp]\w*|vpblendd|vps[lr][la]v\w+"),
    ("sse4.2 avx", r"vpcmp[ei]str\w+"),
    ("avx", rf"v(add|sub|mul|div|sqrt|min|max){P}|v(addsub|hadd|hsub)p[sd]|v(and|andn|or|xor)p[sd]|vcmp\w*{P}|vu?comis[sd]|vrcp[ps]s|vrsqrt[ps]s|vdpp[sd]"
            r"|vcvt(dq|pd|ps|sd|si|ss|tpd|tps|tsd|tss)2\w+(?<!2ph)(?<!bf16)|vshufp[sd]|vunpck\w+|vblend\w+|vround\w+|vbroadcast(s[sd]|f128)|v(extract|insert)(f128|ps)"
            r"|vperm2f128|vpermilp[sd]|vtestp[sd]|vzero\w+|vmaskmov\w+|vlddqu|v(ld|st)mxcsr"
            r"|vmov(a|u)?p[sd]|vmov[dq]|vmovs[sd]|vmovdq[au]|vmovddup|vmovs[hl]dup|vmovnt\w+|vmov[hl]p[sd]|vmovhlps|vmovlhps|vmovmskp[sd]"
            r"|vp(abs|ack|add|align|and|andn|avg|blendvb|blendw|cmpeq|cmpgt|extr|hadd|hminpos|hsub|insr|madd(ubsw|wd)|max|min|movmsk|mov[sz]x|mul|or|sadbw|shuf|sign|sll|sra|srl|sub|test|unpck|xor)\w*"
            r"|vmpsadbw|vaesimc|vaeskeygenassist"),
]
EVEX = [
    ("fp16", r"v\w+(ph|sh)x?|vcvtt?(ph|sh)2\w+|vmovw|vf\w*(ph|sh)"), ("bf16", r"vcvtne2?ps2bf16|vdpbf16ps"), ("ifma", r"vpmadd52\w+"), ("vnni", r"vpdpbusds?|vpdpwssds?"),
    ("gfni", r"vgf2p8\w+"), ("bitalg", r"vpopcnt[bw]|vpshufbitqmb"), ("vpopcntdq", r"vpopcnt[dq]"), ("vbmi2", r"vp(compress|expand)[bw]|vpsh[lr]d\w+"),
    ("vbmi", r"vperm[it]?2?b|vpmultishiftqb"), ("avx512cd", r"vpconflict[dq]|vplzcnt[dq]|vpbroadcastm\w+"),
    ("avx512dq", r"v(and|andn|or|xor)p[sd]|vcvtt?p[sd]2u?qq|vcvtu?qq2p[sd]x?y?|v(extract|insert)[fi](64x2|32x8)|vbroadcast[fi](64x2|32x2|32x8)|vfpclass\w+|vpmullq|vrange\w+|vreduce\w+"
                 r"|vpmov[dq]2m|vpmovm2[dq]|vp(extr|insr)[dq]"),
    ("avx512bw", r"vdbpsadbw|vmovdqu(8|16)|vp(abs|blendm|broadcast|cmpu?|cmp\w*|cmpeq|cmpgt|max[su]|min[su]|add|adds|addus|sub|subs|subus|avg|testn?m|extr|insr|erm[it]?2?|erm)[bw]|vperm([it]2)?w|vpmov(us|s)?wb|vpmov[bw]2m|vpmovm2[bw]"
                 r"|vpack\w+|vpalignr|vpmadd(ubsw|wd)|vpmulh\w+|vpmullw|vpsadbw|vpshuf(b|[hl]w)|vps([lr]l|ra)v?w|vps[lr]ldq|vpunpck[hl](bw|wd)|vpmov[sz]xbw"),
    ("avx512f", rf"v(add|sub|mul|div|sqrt|min|max){P}|vcmp\w*{P}|vu?comis[sd]|vf(n?m)(add|sub)(add|sub)?(132|213|231){P}|vcvtt?(dq|pd|ps|sd|si|ss|usi|udq)2(dq|pd|ps|sd|si|ss|usi|udq|ph)x?y?"
                rf"|vcvt(t?sd|t?ss)2u?si|vcvtph2ps|vfixupimm\w+|vgetexp{P}|vgetmant{P}|vrndscale{P}|vscalef{P}|vrcp14{P}|vrsqrt14{P}|vshufp[sd]|vshuf[fi]\w+|vunpck\w+|vblendm\w+|valign[dq]"
                r"|vbroadcast(s[sd]|[fi]32x4|[fi]64x4)|v(extract|insert)([fi]32x4|[fi]64x4|ps)|v?p?(gather|scatter)[dq]\w+|v(p?gather|p?scatter)\w+|vcompressp[sd]|vexpandp[sd]|vp(compress|expand)[dq]"
                r"|vmov(a|u)p[sd]|vmov[dq]|vmovs[sd]|vmovdq[au](32|64)|vmovddup|vmovs[hl]dup|vmovnt\w+|vmov[hl]p[sd]|vmovhlps|vmovlhps"
                r"|vperm(d|q|ps|pd|[it]2(d|q|ps|pd))|vpermilp[sd]|vp(abs|add|and|andn|broadcast|cmp|cmpu|cmpeq|cmpgt|max[su]|min[su]|or|rol|ror|rolv|rorv|sll|sra|srl|sllv|srav|srlv|sub|ternlog|xor|testn?m|blendm)[dq]"
                r"|vpcmp\w+[dq]|vpmov(us|s)?[dq][bwd]|vpmov[sz]x(bd|bq|wd|wq|dq)|vpmul(dq|udq|ld)|vpshufd|vpunpck[hl]q?dq"),
]
WIDE = {"vaes": r"vaes(enc|dec)(last)?", "vpclmul": r"vpclmul\w+"}


def needs(encoding, text):
    """The features that this instruction needs, or None if it isn't one that may be run."""
    name = observe.mnemonic(text)
    if re.search(r"\br(1[6-9]|2\d|3[01])[bwd]?\b|\{(nf|rex2)", text):
        return None                      # APX
    if re.search(r"\b[xyz]mm(1[6-9]|2\d|3[01])\b|\{", text) and encoding != "evex":
        return None
    for feature, pattern in WIDE.items():
        if encoding != "legacy" and re.fullmatch(pattern, name):
            base = {"vaes": "aes", "vpclmul": "pclmul"}[feature]
            return ["avx512f", feature] + ([] if "zmm" in text else ["avx512vl"]) if encoding == "evex" else ["avx", feature if "ymm" in text else base]
    for features, pattern in {"legacy": LEGACY, "vex": VEX, "evex": EVEX}[encoding]:
        if re.fullmatch(pattern, name):
            out = [f for f in features.split() if f != "-"]
            if encoding == "vex" and "ymm" in text and re.match(r"v(p|mpsad|movntdqa)(?!ermil|test)", name) and "avx" in out:
                out.append("avx2")
            if encoding == "evex":
                scalar = re.search(r"(s[sdh]|si|[sd]2si|vmov[dqw]|vp(extr|insr)\w)$", name) or "extractps" in name or "insertps" in name
                out += ["avx512f"] + ([] if scalar or "zmm" in text or re.search(r"\{(r[nudz]-)?sae\}", text) else ["avx512vl"])
            return out
    return None


# --- random encodings

# Opcodes that random bytes seldom hit: CRC32, text comparison, AES, SHA and carryless multiply, then
# with VEX the mask registers and gathers, and with EVEX gathers and scatters.
SELDOM = [([0xF2], [0x0F, 0x38, 0xF0]), ([0xF2], [0x0F, 0x38, 0xF1])] + [([0x66], [0x0F, 0x3A, x]) for x in (0x60, 0x61, 0x62, 0x63, 0x44, 0xDF)] \
    + [([], [0x0F, 0x38, x]) for x in range(0xC8, 0xCE)] + [([], [0x0F, 0x3A, 0xCC])] + [([0x66], [0x0F, 0x38, x]) for x in range(0xDB, 0xE0)]
MASKS = [(1, x) for x in [*range(0x41, 0x4C), 0x90, 0x91, 0x92, 0x93, 0x98, 0x99]] + [(3, x) for x in range(0x30, 0x34)]
GATHERS = [(2, x) for x in range(0x90, 0x94)]


def random_code(rng, encoding):
    """Bytes of an instruction with its operands, and where its 32-bit displacement is, if any."""
    b = lambda: rng.getrandbits(8)
    prefix, tail, indexed = [], [b() for _ in range(9)], False
    seldom = rng.random() < .15
    if encoding == "legacy":
        if rng.random() < .06:
            prefix.append(0x67)
        if rng.random() < .05:
            prefix.append(rng.choice([0x64, 0x65]))
        prefix += rng.choice([[], [], [], [0x66], [0x66], [0xF3], [0xF2], [0xF0]])
        prefix += [] if rng.random() < .4 else [0x40 | rng.getrandbits(4)] if rng.random() < .5 else [0x48 | rng.getrandbits(3)]
        op = rng.choice([[b()], [0xD8 | rng.getrandbits(3)], [0x0F, b()], [0x0F, b()], [0x0F, 0x38, b()], [0x0F, 0x3A, b()], [rng.choice([0xA4, 0xA6, 0xAA, 0xAC, 0xAE]) | rng.getrandbits(1)],
                         [rng.choice([0xC0, 0xC1, 0xD0, 0xD1, 0xD2, 0xD3, 0xF6, 0xF7])]])
        if seldom:
            first, op = rng.choice(SELDOM)
            prefix = first + ([] if rng.random() < .4 else [0x40 | rng.getrandbits(4)])
    elif encoding == "vex":
        if rng.random() < .3:
            op = [0xC5, (b() & 0xF8) | rng.getrandbits(3), b()]
        else:
            op = [0xC4, (b() & 0xE0) | rng.choice([1, 2, 2, 3]), b(), b()]
        if seldom:
            table, x = rng.choice(MASKS + 3 * GATHERS)
            indexed = table == 2
            op = [0xC4, 0xE0 | table, b() & 0x87 | 1 if indexed else rng.choice([0x78, b() | 0x40]), x]
    else:
        maps = rng.choice([1, 2, 2, 3, 5, 6])
        op = [0x62, (b() & 0xF0) | maps, b() | 4, b(), b()]
        if rng.random() < .3:            # no mask
            op[3] &= 0xF8
            op[3] &= 0x7F
        if seldom:
            table, x = rng.choice(GATHERS + [(2, x) for x in range(0xA0, 0xA4)])
            indexed = True
            op = [0x62, (b() & 0xF0) | table, 0x7D | b() & 0x80, b() & 0x68 | 1 + rng.randrange(7), x]
    shape = rng.random()
    if shape < .5 and not indexed:
        modrm, more, at = 0xC0 | rng.getrandbits(6), [], None
    else:
        mod = rng.choice([0, 1, 2, 2])
        modrm = mod << 6 | (rng.getrandbits(3) << 3 | 4 if indexed else rng.getrandbits(6))
        more, at = [], None
        sib = modrm & 7 == 4
        if sib:
            more.append(b())
        if mod == 2 or mod == 0 and (modrm & 7 == 5 or sib and more[0] & 7 == 5):
            at = len(prefix) + len(op) + 1 + len(more)
            more += list(struct.pack("<i", rng.choice([rng.randrange(-300, 300), rng.randrange(-2**31, 2**31)])))
        elif mod == 1:
            more.append(b())
    return bytes((prefix + op + [modrm] + more + tail)[:24]), at


def sure(code, text):
    """Whether these bytes are a documented spelling, for the few where objdump accepts others."""
    name = observe.mnemonic(text)
    i = 0
    while code[i] in (0x66, 0x67, 0xF2, 0xF3, 0xF0, 0x64, 0x65) or code[i] & 0xF0 == 0x40:
        i += 1
    op, reg, low = code[i], code[i + 1] >> 3 & 7, code[i + 1]
    if op in (0xC0, 0xC1, 0xD0, 0xD1, 0xD2, 0xD3) and reg == 6 or op in (0xF6, 0xF7) and reg == 1:
        return False
    if op & 0xF8 == 0xD8 and low >= 0xC0 and (op, low & 0xF8) in {(0xDC, 0xD0), (0xDC, 0xD8), (0xDD, 0xC8), (0xDE, 0xD0), (0xDF, 0xC0), (0xDF, 0xC8), (0xDF, 0xD0), (0xDF, 0xD8)}:
        return False
    before = set(code[:i])
    # A repeat prefix belongs to string instructions, and LOCK to those that change memory.
    if before & {0xF2, 0xF3} and re.search(r"(^|\s)(rep\w*|xacquire|xrelease|bnd)\s", text) and name not in ("movs", "stos", "lods", "cmps", "scas"):
        return False
    if 0xF0 in before and (not re.match(r"lock\s", text) or name not in "adc add and btc btr bts cmpxchg cmpxchg8b cmpxchg16b dec inc neg not or sbb sub xadd xchg xor".split()
                           or not re.search(r"^lock\s+\S+\s+[^,]*\[", text)):
        return False
    return not re.search(r"(^|\s)(rex\S*|data16)\s", text)


REGISTER = {}
for i, n in enumerate("ax cx dx bx sp bp si di".split()):
    REGISTER.update({"r" + n: i, "e" + n: i})
for i in range(8, 16):
    REGISTER.update({f"r{i}": i, f"r{i}d": i})


# --- random states

def float_bits(rng, width):
    """A number in one of the formats, more often near its edges."""
    e, m = {16: (5, 10), 32: (8, 23), 64: (11, 52)}[width]
    bias, top = (1 << e - 1) - 1, (1 << e) - 1
    exponent = rng.choice([0, 0, 1, top, top, top - 1, bias, bias + 1, bias - 1, bias + rng.randrange(-4, 5), bias + m + rng.randrange(-2, 3), rng.randrange(top + 1), rng.randrange(top + 1)])
    exponent = min(max(exponent, 0), top)
    return rng.getrandbits(1) << width - 1 | exponent << m | rng.choice([0, 0, 1, 1 << m - 1, (1 << m) - 1, rng.getrandbits(m), rng.getrandbits(m)])


def integer(rng, width=64):
    return rng.choice([0, 1, 2 ** width - 1, 2 ** (width - 1), 2 ** (width - 1) - 1, 0x7F, 0x80, 0xFF, rng.getrandbits(width), rng.getrandbits(width), rng.getrandbits(width),
                       rng.getrandbits(max(width // 2, 1)), rng.getrandbits(8)]) % 2 ** width


def filled(rng, size, hint):
    """Bytes for a register or for memory, in lanes that suit the instruction."""
    if hint == "text":
        return bytes(rng.choice(b"\0aab") for _ in range(size))
    width = {"h": 16, "s": 32, "d": 64}.get(hint) or rng.choice([8, 16, 32, 64, 16, 32, 64])
    number = float_bits if hint in ("h", "s", "d") and rng.random() < .9 else integer
    shared = [number(rng, width) for _ in range(2)]
    lanes = [rng.choice(shared) if rng.random() < .2 else number(rng, width) for _ in range(size * 8 // width + 1)]
    return b"".join(x.to_bytes(width // 8, "little") for x in lanes)[:size]


def extended(rng):
    """An 80-bit x87 number."""
    exponent = rng.choice([0, 1, 0x3FFE, 0x3FFF, 0x4000, 0x403D, 0x403E, 0x7FFE, 0x7FFF, 0x7FFF, 0x3FFF + rng.randrange(-70, 70), rng.getrandbits(15)])
    one = 1 << 63 if exponent and rng.random() < .95 else 0
    return rng.getrandbits(1) << 79 | exponent << 64 | one | rng.choice([0, 0, 1 << 62, (1 << 63) - 1, 1, rng.getrandbits(63), rng.getrandbits(63), rng.getrandbits(20) << 43])


def hint_of(text):
    name = observe.mnemonic(text)
    if "str" in name and "pcmp" in name:
        return "text"
    if name.startswith("f"):
        return "d" if "QWORD" in text else "s"
    if "2" in name and "cvt" in name:
        name = name.split("2")[0]
    m = re.search(r"[ps]([hsd])x?$", name)
    return m[1] if m and not name.startswith(("vpmov", "pmov", "shuf")) else None


def state(rng, code, at, text, length):
    """A random state in which the operands of this instruction mostly lie in the pages of the case."""
    name, hint = observe.mnemonic(text), hint_of(text)
    family = observe.family(text)
    wide = "zmm" in text or re.search(r"\b[xy]mm(1[6-9]|2\d|3[01])\b|\bk[0-7]\b", text)
    gpr = [integer(rng) for _ in range(16)]
    gpr[4] = STACK + rng.choice([0x800, 0x800, 0x808, 0x7F0, 0x804, 0xFF8, 0x7FE])
    code = bytearray(code[:length])
    fs, gs = rng.choice([(0, 0), (rng.getrandbits(40), rng.getrandbits(46)), (rng.randrange(4096), rng.randrange(4096))])
    if family == "multiply and divide" and "div" in name and rng.random() < .8:
        gpr[2] = rng.choice([0, 0, rng.getrandbits(6)])
    if name in ("loop", "loope", "loopne", "jrcxz", "jecxz"):
        gpr[1] = rng.choice([0, 1, 2, 2 ** 32, rng.getrandbits(64)])

    # Where an operand in memory goes: mostly aligned, sometimes not, at the end of a page, in the page
    # that may not be written, or where there is no page.
    place = rng.random()
    exact = "lock" in text or name in ("xchg", "cmpxchg16b", "cmpxchg8b")
    spot = DATA + 0x800 + 64 * rng.randrange(-2, 3)
    if place > .60 and not exact:
        spot += rng.choice([1, 2, 3, 4, 8, 12, 16, 20, 32, 40, 48, rng.randrange(64)])
    elif place > .60:
        spot += 16 * rng.randrange(4)
    if place > .85 and not exact:
        spot = DATA + 0x1000 - rng.choice([1, 2, 4, 6, 8, 12, 16, 24, 32, 48, 60])
    if place > .92:
        spot = FIXED + rng.choice([0, 0x40, 0x800] + ([] if exact else [0x801, 0xFF8, 0xFF0, 0xFFF]))
    if place > .97:
        spot = rng.choice([0x202000, 0x8000000000000000, 0x7FFFFFFFFFF8, 0x1000]) & (2 ** 32 - 1 if "addr32" in text or re.search(r"\[e", text) else 2 ** 64 - 1)
    vectors = {}
    if name in ("movs", "cmps", "scas", "stos", "lods"):
        size = rng.choice([0, 1, 2, 3, 4, 7, 20])
        gpr[1] = size
        near = lambda: DATA + 0x800 + rng.choice([0, 8, 16, 3, 64, 100, -40, -3]) if rng.random() < .9 else DATA + 0x1000 - rng.choice([1, 2, 8, 16, 30])
        gpr[6], gpr[7] = near(), near()
        if "addr32" in text or 0x67 in code[:3]:
            gpr[1], gpr[6], gpr[7] = (x | rng.getrandbits(32) << 32 for x in (gpr[1], gpr[6], gpr[7]))
    elif m := re.search(r"(?:(fs|gs):)?\[([^\]]*)\]", text) or re.search(r"(fs|gs|ds):(0x[0-9a-f]+)", text):
        segment, inside = m[1], m[2]
        if name in ("lea", "nop"):
            segment = None
        narrow = bool(re.search(r"\be\w\w\b|\br\d+d\b", inside))
        modulus = 2 ** 32 if narrow else 2 ** 64
        aim = (spot - {"fs": fs, "gs": gs}.get(segment, 0)) % 2 ** 64
        if segment in ("fs", "gs") and narrow:
            fs, gs = fs % 4096, gs % 4096
            aim = spot - (fs if segment == "fs" else gs)
        terms, disp, lanes = {}, 0, None
        for sign, term in re.findall(r"([+-]?)([^+-]+)", inside):
            if re.fullmatch(r"0x[0-9a-f]+", term):
                disp += int(term, 16) * (-1 if sign == "-" else 1)
            elif re.match(r"[xyz]mm", term):
                lanes = term.split("*")
            elif term in ("riz", "eiz") or term.startswith(("riz*", "eiz*")):
                pass
            elif term in ("rip", "eip"):
                terms["rip"] = 1
            else:
                r, _, scale = term.partition("*")
                terms[r] = terms.get(r, 0) + int(scale or 1)
        if "rip" in terms and at is None:
            return None                  # an opcode was taken for a prefix, so the bytes are not as planned
        if at is not None and (not terms or "rip" in terms) and at + 4 <= length:
            struct.pack_into("<i", code, at, ((aim - ((START + length) if "rip" in terms else 0) + 2 ** 31) % 2 ** 32) - 2 ** 31)
        elif terms:
            regs = list(terms.items())
            rest = aim - disp
            # Pick the register with scale 1 last, so that the sum can come out as wanted.
            regs.sort(key=lambda x: -x[1])
            for r, scale in regs[:-1]:
                value = rng.choice([rng.randrange(-64, 64), rng.getrandbits(62)]) % 2 ** 64
                gpr[REGISTER[r]] = value
                rest -= scale * value
            r, scale = regs[-1]
            twos = scale & -scale
            rest -= rest % twos
            gpr[REGISTER[r]] = (rest // twos * pow(scale // twos, -1, modulus)) % modulus | (rng.getrandbits(32) << 32 if narrow else 0)
        if lanes:
            quad = re.search(r"(gather|scatter)q", name)
            unit = 8 if quad else 4
            vectors[int(lanes[0][3:])] = b"".join((rng.randrange(-6, 7) * rng.choice([1, 4, 8]) % 2 ** (8 * unit)).to_bytes(unit, "little") for _ in range(64 // unit))
        if re.fullmatch(r"bt[crs]?", name) and (r := re.search(r",\s*(\w+)$", text)):
            number = {**REGISTER, **{f"r{i}w": i for i in range(8, 16)}, **{n[1:]: i for n, i in REGISTER.items() if n.startswith("e")}}.get(r[1])
            if number is not None and r[1] not in inside:
                gpr[number] = rng.randrange(-300, 300) % 2 ** 64
        if name == "movdir64b" and (r := re.search(r"movdir64b\s+(\w+)", text)) and r[1] not in terms:
            gpr[REGISTER[r[1]]] = DATA + 0x800 + rng.choice([0, 64, 128, 0, 64, 8])
    if family == "jumps and calls" and re.search(r"\s0x[0-9a-f]+$", text):
        # Land in the page of the code, where every other byte is INT3, and not in the jump itself.
        long = length > 4 and (code[length - 5] in (0xE8, 0xE9) or code[length - 5] & 0xF0 == 0x80)
        if long and rng.random() < .9:
            struct.pack_into("<i", code, length - 4, rng.choice([-1, 1]) * rng.randrange(0x20, 0x700))
        elif not long and code[length - 1] >= 0xF0:
            code[length - 1] = rng.getrandbits(7)
    if name == "xlat":
        gpr[3] = DATA + 0x7C0
    if "maskmov" in name and "[" not in text or name in ("maskmovq", "maskmovdqu", "vmaskmovdqu"):
        gpr[7] = spot
    if name.startswith("leave"):
        gpr[5] = STACK + rng.choice([0x800, 0x7F0, 0x810, 0x803])
    if name.startswith("enter"):
        gpr[5] = STACK + 0x810
    if name in ("jmp", "call") and re.fullmatch(r"(call|jmp)\s+r\w+", text):
        gpr[REGISTER[text.split()[1]]] = CODE + rng.randrange(0x900, 0x1000)

    data = {DATA: bytearray(filled(rng, 0x180, hint)), FIXED: bytearray(filled(rng, 0x40, hint)), STACK: bytearray(filled(rng, 0x40, None))}
    pages = [(CODE, 5, 0xCC, [(START, bytes(code))]),
             (DATA, 6, rng.choice([0, 0xFF, 0x41]), [(DATA + 0x780, bytes(data[DATA])), (DATA + 0xFC0, filled(rng, 64, hint))]),
             (FIXED, 4, 0x3F, [(FIXED, bytes(data[FIXED]))]),
             (STACK, 6, 0, [(STACK + 0x7E0, bytes(data[STACK]))])]
    if name == "ret":
        gpr[4] = STACK + 0x800
        pages[3][3].append((STACK + 0x800, struct.pack("<Q", CODE + rng.randrange(0x900, 0x1000))))
    if name in ("jmp", "call") and "[" in text:
        for base, i in ((DATA, 1), (FIXED, 2)):
            if base <= spot <= base + 0xFF8:
                pages[i][3].append((spot, struct.pack("<Q", CODE + rng.randrange(0x900, 0x1000))))

    size = 64 if wide else 32
    # Seven values take turns in the registers, which keeps the cases short.
    vec = [filled(rng, size, hint) for _ in range(7)]
    for i, v in vectors.items():
        vec[i % 7] = v[:size]
    mask = [rng.choice([0, 2 ** 64 - 1, rng.getrandbits(64), rng.getrandbits(64), rng.getrandbits(8)]) for _ in range(8)] if wide else [0]
    mxcsr = rng.choice([0x1F80, 0x1F80, 0x1F80, 0x1FBF, 0x3F80, 0x5F80, 0x7F80, 0x9FC0, 0x1FC0, 0x9F80, 0x1F80 & ~(1 << rng.randrange(7, 13)), rng.getrandbits(16)])
    x87 = [0] * 10 + [0x37F, 0, 0, 0]
    if family in ("x87", "MMX"):
        top, valid = rng.randrange(8), rng.choice([0xFF, 0xFF, rng.getrandbits(8)])
        control = 0x40 | rng.choice([0x3F, 0x3F, 0x3F, rng.getrandbits(6)]) | rng.choice([0, 2, 3, 3]) << 8 | rng.getrandbits(2) << 10
        raised = rng.choice([0, 0, rng.getrandbits(7)])
        raised &= control | 0x40        # nothing is pending, so that this instruction runs
        x87 = [extended(rng) for _ in range(8)] + [valid, top << 11 | rng.getrandbits(3) << 8 | rng.getrandbits(1) << 14 | raised, control,
                                                    rng.getrandbits(11), CODE + rng.getrandbits(11), DATA + rng.getrandbits(11)]
    flags = FLAGS | sum(1 << i for i in (0, 2, 4, 6, 7, 11) if rng.random() < .5) | (1 << 10 if rng.random() < (.4 if family == "string instructions" else .1) else 0)
    return {"gpr": gpr, "rip": START, "flags": flags, "mxcsr": mxcsr, "fs": fs, "gs": gs, "x87": x87, "mask": mask,
            "vec": [int.from_bytes(v, "little") for v in vec], "pages": pages}, bytes(code)


def samples(rng, count, words):
    """Random cases: as many from each family as there are, going round all its names and encodings."""
    pool = collections.defaultdict(lambda: collections.defaultdict(list))
    has = lambda f: words.get(BITS[f][:3], 0) >> BITS[f][3] & 1
    for encoding, tries in (("legacy", 80000), ("vex", 50000), ("evex", 120000)):
        codes = [random_code(rng, encoding) for _ in range(tries)]
        lengths = observe.disassemble([c for c, _ in codes], True)
        for (code, at), (text, length) in zip(codes, lengths):
            if length > 15 or "bad" in text:
                continue
            need = needs(encoding, text)
            if need is None or not all(map(has, need)) or encoding == "legacy" and not sure(code, text):
                continue
            family = observe.family(text)
            pool[family][encoding, observe.mnemonic(text), "[" in text].append((code[:length], at, text, length))
    out, names = [], {f: [rng.sample(v, len(v)) for _, v in sorted(g.items())] for f, g in sorted(pool.items())}
    for g in names.values():
        rng.shuffle(g)
    while len(out) < count and names:
        for f in list(names):
            g = names[f]
            bucket = g.pop(0)
            code, at, text, length = bucket.pop()
            if bucket:
                g.append(bucket)
            if not g:
                del names[f]
            if made := state(rng, code, at, text, length):
                loaded, code = made
                out.append({"name": text, "was": (observe.mnemonic(text), length), "family": f, "encoding": "legacy" if code[0] not in (0xC4, 0xC5, 0x62) else "EVEX" if code[0] == 0x62 else "VEX", "bytes": code, "loaded": loaded})
    # Setting a displacement may have hit something else.
    shown = observe.disassemble([c["bytes"] for c in out], True)
    for c, (text, length) in zip(out, shown):
        c["name"], c["fits"] = text, c.pop("was") == (observe.mnemonic(text), length)
    return [c for c in out if c["fits"]]


# --- the processor

def describe(binary):
    """The words of CPUID by leaf, subleaf and register."""
    words = {}
    for line in subprocess.run([binary, "describe"], capture_output=True, text=True, check=True).stdout.splitlines():
        leaf, sub, *values = (int(x, 16) for x in line.split())
        words.update({(leaf, sub, r): v for r, v in enumerate(values)})
    return words


def text_of(words, places):
    return b"".join(words[p].to_bytes(4, "little") for p in places).replace(b"\0", b"").decode().strip()


def page_bytes(page, changes=()):
    base, _, fill, rs = page
    out = bytearray([fill]) * 4096
    for a, b in [*rs, *changes]:
        if base <= a < base + 4096:
            out[a - base:a - base + len(b)] = b
    return bytes(out)


def pack(l):
    x, top = l["x87"], l["x87"][9] >> 11 & 7
    vec = b"".join(l["vec"][i % len(l["vec"])].to_bytes(64, "little") for i in range(32))
    st = b"".join(x[(top + i) % 8].to_bytes(16, "little") for i in range(8))
    return MACHINE.pack(*l["gpr"], l["rip"], l["flags"], l["fs"], l["gs"], l["mxcsr"], x[10], x[9], x[8], x[11], 0, x[12], x[13], st,
                        *(l["mask"][i % len(l["mask"])] for i in range(8)), vec, *(p[1] for p in l["pages"]), b"".join(map(page_bytes, l["pages"])))


def view(l):
    """The registers in the order of `Observe::view`."""
    return [*l["gpr"], l["rip"], l["flags"] & FLAG_BITS, l["mxcsr"], l["fs"], l["gs"], *(l["vec"][i % len(l["vec"])] for i in range(32)),
            *(l["mask"][i % len(l["mask"])] for i in range(8)), *l["x87"]]


def observed(binary, cases, words, chip):
    """Run the cases on the processor and note what each did."""
    r = subprocess.run([binary, "run"], input=b"".join(pack(c["loaded"]) for c in cases), capture_output=True, timeout=120)
    size = OUTCOME.size + MACHINE.size
    if r.returncode or len(r.stdout) != size * len(cases):
        sys.exit(f"the harness stopped after {len(r.stdout) // size} of {len(cases)} cases: {r.stderr.decode()}")
    with open(f"{observe.REPO}/lib/x86/Config/Feature.hthr") as f:
        asked = {(int(a, 0), int(b, 0), "eax ebx ecx edx".split().index(r)) for a, b, r in re.findall(r"leaf = (\w+), subleaf = (\w+), reg = CpuidReg::(\w+)", f.read())}
    leaves = [(*k, v) for k, v in sorted(words.items()) if v and k in asked]
    for i, c in enumerate(cases):
        trap, error, address = OUTCOME.unpack_from(r.stdout, i * size)
        m = MACHINE.unpack_from(r.stdout, i * size + OUTCOME.size)
        gpr, (rip, flags, fs, gs, mxcsr, fcw, fsw, ftw, fop, _, fip, fdp, st), mask, vec, pages = m[:16], m[16:29], m[29:37], m[37], m[42]
        top = fsw >> 11 & 7
        x87 = [int.from_bytes(st[16 * ((p - top) % 8):][:10], "little") for p in range(8)] + [ftw, fsw, fcw, fop, fip, fdp]
        if trap == 3:
            rip -= 1
        after = [*gpr, rip, flags & FLAG_BITS, mxcsr, fs, gs, *(int.from_bytes(vec[64 * j:][:64], "little") for j in range(32)), *mask, *x87]
        c["hidden"] = trap == 14 and address >= KERNEL
        if c["hidden"]:
            error &= ~1                 # as if there was none, which is what the case says
        c["stop"] = [] if trap == 3 else [trap, address, error] if trap == 14 else [trap, error] if trap in (12, 13) else [trap]
        c["regs"] = {j: b for j, (a, b) in enumerate(zip(view(c["loaded"]), after)) if a != b}
        c["memory"] = []
        for page, base in enumerate(BASES):
            was, now = page_bytes(c["loaded"]["pages"][page]), pages[4096 * page:][:4096]
            j = 0
            while was[j:] != now[j:]:
                start = next(k for k in range(j, 4096) if was[k] != now[k])
                j = start + next((k for k in range(0, 4096 - start) if was[start + k:start + k + 8] == now[start + k:start + k + 8]), 4096 - start)
                c["memory"].append((base + start, now[start:j]))
        c.update(kind=c["encoding"], id=f"hardware{i}", chip=chip, leaves=leaves, answers=[], fault=None,
                 scope={"flags": FLAG_BITS, "mxcsr": True, "vec_bits": 512, "vecs": 32, "bases": True, "others": True})
    return cases


CHIPS = {("GenuineIntel", 6, 0x6A): "iceLake", ("GenuineIntel", 6, 0x8F): "sapphireRapids", ("GenuineIntel", 6, 0xCF): "emeraldRapids",
         ("GenuineIntel", 6, 0xAD): "graniteRapids", ("AuthenticAMD", 0x19, 0x01): "zen3", ("AuthenticAMD", 0x19, 0x11): "zen4", ("AuthenticAMD", 0x1A, 0x02): "zen5"}


def chip_of(vendor, family, model, words):
    """The chip of the model that this is. A hypervisor may hide the model number. Of those that the
    model knows, only Granite Rapids has AMX-FP16."""
    if chip := CHIPS.get((vendor, family, model)):
        return chip
    if vendor == "GenuineIntel" and words[7, 1, 0] >> 21 & 1:
        return "graniteRapids"
    sys.exit("which chip is this? Say it with --chip, by its name in lib/x86/Chip/Chip.hthr")


def keep(path, title, cases):
    """Write the cases with what the processor did, so that `replay` can judge them again."""
    with gzip.open(path, "wt") as f:
        json.dump({"processor": title, "cases": cases}, f, default=lambda b: {"hex": b.hex()})


def kept(path):
    with gzip.open(path, "rt") as f:
        d = json.load(f, object_hook=lambda o: bytes.fromhex(o["hex"]) if set(o) == {"hex"} else o)
    for c in d["cases"]:
        c["regs"] = {int(k): v for k, v in c["regs"].items()}
    return d["processor"], d["cases"]


def measure(a):
    """Run random cases here."""
    with tempfile.TemporaryDirectory() as folder:
        binary = os.path.join(folder, "hardware")
        subprocess.run(["gcc", "-O1", "-fno-stack-protector", "-o", binary, os.path.join(os.path.dirname(os.path.abspath(__file__)), "hardware.c")], check=True)
        words = describe(binary)
        signature = words[1, 0, 0]
        family, model = (signature >> 8 & 15) + (signature >> 20 & 255), signature >> 4 & 15 | signature >> 12 & 0xF0
        vendor = text_of(words, [(0, 0, 1), (0, 0, 3), (0, 0, 2)])
        chip = a.chip or chip_of(vendor, family, model, words)
        observe.ISA = "amd64" if vendor == "AuthenticAMD" else "intel64"
        title = (f"{vendor}, {text_of(words, [(0x80000002 + i, 0, r) for i in range(3) for r in range(4)])}, family {family}, model {model}, stepping {signature & 15}, "
                 + (f"under the hypervisor {text_of(words, [(0x40000000, 0, r) for r in (1, 2, 3)])}" if words[1, 0, 2] >> 31 else "no hypervisor reported") + f", compared as {chip}")
        return title, [] if a.what == "describe" else observed(binary, samples(random.Random(a.seed), a.count, words), words, chip)


STOPS = {0: "#DE", 6: "#UD", 12: "#SS", 13: "#GP", 14: "#PF", 16: "#MF", 17: "#AC", 19: "#XM", 1000: "too long"}


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("what", choices=["describe", "run", "replay"])
    p.add_argument("file", nargs="?")
    p.add_argument("--count", type=int, default=4000)
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--chip")
    p.add_argument("--family")
    p.add_argument("--part", help="K/N: every Nth case from the Kth on")
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--size", type=int, default=60)
    p.add_argument("--save")
    p.add_argument("--keep")
    p.add_argument("--open", action="store_true")
    p.add_argument("--spoil", action="store_true")
    a = p.parse_args()
    title, cases = kept(a.file) if a.what == "replay" else measure(a)
    print(title)
    if a.what == "describe":
        return
    if a.save:
        keep(a.save, title, cases)
        print(observe.table([(c["family"], STOPS.get(c["stop"][0], str(c["stop"][0])) if c["stop"] else "INT3") for c in cases], ["INT3", *STOPS.values()]))
        return
    cases = [c for c in cases if (a.family or "") in c["family"]]
    if a.keep:
        random.Random(a.seed).shuffle(cases)
        observe.sample(a.keep, ["What a processor did with some random instructions. CPUID says:", title.replace(", under", ",\n// under") + ".",
                                "The model has to do the same. The comment above each case is what objdump calls it."],
                       cases, a.count, a.jobs, f"hardware.py run --save FILE, then replay FILE --keep OUT --count {a.count}")
        return
    if a.part:
        k, n = map(int, a.part.split("/"))
        cases = cases[k::n]
    if a.spoil:
        observe.report_spoiled(cases, random.Random(a.seed), a.jobs, a.size)
    observe.report(cases, observe.judge(cases, a.jobs, a.size))
    print(f"Linux hides one bit of the page-fault error code in {sum(c['hidden'] for c in cases)} cases.")
    if a.open:
        observe.report_open(cases, a.jobs, a.size)


if __name__ == "__main__":
    main()
