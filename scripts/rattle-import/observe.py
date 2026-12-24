"""What replay.py and hardware.py share: writing cases for lib/x86/Tests/Observe.hthr,
having Heather's kernel compute them, and counting.

A case is a dictionary with

    name, family, kind       for the reports
    chip, leaves             which chip ran it, and what CPUID said (see `Tested`)
    processor                a name for the two together, if cases of several are in one run
    loaded                   gpr, rip, flags, mxcsr, fs, gs, x87, mask, vec, pages
    scope                    flags, mxcsr, vec_bits, vecs, bases, others
    regs                     each register that changed: its place in `Observe::view` -> value
    memory                   runs of bytes that changed: (address, bytes)
    stop                     what `Seen.stop` says, or None if only `fault` is known
    fault                    number of `Observe::faultKind`, when no registers were recorded
    answers                  for what the chip may do either way, usually none

where a page is (base, access, fill byte, [(address, bytes)]). A recording that has only a part of
the registers or of the memory has these in place of `regs` and `stop`, and `partly.hthr` compares it:

    looks                    each register that was seen: (place, bits that were not, value without those)
    unseen                   the bytes that may have changed unseen: (address, length)"""
import collections
import os
import random
import re
import resource
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
IMPORTS = ["Base::Bits", "Chip::Chip", "Init::Basic", "State::Mxcsr", "Std::List", "Tests::Observe"]
FIRST_VECTOR = 21
# Whose reading of a branch with an operand-size prefix objdump follows: "amd64" or "intel64".
ISA = "amd64"


def number(n):
    return str(n) if n < 10 else f"0x{n:X}"


def numbers(ns):
    return "[" + ", ".join(map(number, ns)) + "]" if ns else "Nil"


def runs(rs):
    """Runs of bytes as address, length and value."""
    return "[" + ", ".join(f"Run::mk({number(a)}, {len(b)}, {number(int.from_bytes(b, 'little'))})" for a, b in rs) + "]" if rs else "Nil"


def truth(b):
    return "true" if b else "false"


def tested(c):
    leaves = ", ".join(f"Word::mk({number(a)}, {number(b)}, {r}, {number(v)})" for a, b, r, v in c["leaves"])
    return f"Tested(chip = Chip::{c['chip']}, leaves = {'[' + leaves + ']' if leaves else 'Nil'})"


def loaded(c):
    s = c["loaded"]
    pages = ", ".join(f"Page::mk({number(b)}, {a}, {number(fill)}, {runs(rs[::-1])})" for b, a, fill, rs in s["pages"])
    return (f"Loaded(gpr = {numbers(s['gpr'])}, rip = {number(s['rip'])}, flags = {number(s['flags'])}, mxcsr = {number(s['mxcsr'])}, "
            f"fsBase = {number(s['fs'])}, gsBase = {number(s['gs'])}, x87 = {numbers(s['x87'])}, mask = {numbers(s['mask'])}, "
            f"vec = {numbers(s['vec'])}, pages = [{pages}])")


def scope(c):
    s = c["scope"]
    return (f"Scope(flags = {number(s['flags'])}, mxcsr = {truth(s['mxcsr'])}, vecBits = {s['vec_bits']}, vecs = {s['vecs']}, "
            f"bases = {truth(s['bases'])}, masksAndX87 = {truth(s['others'])})")


def processor(c):
    return c.get("processor", "processor")


def looks(c):
    return "[" + ", ".join(f"Look::mk({p}, {number(unseen)}, {number(v)})" for p, unseen, v in sorted(c["looks"])) + "]" if c["looks"] else "Nil"


def differences(c):
    """The term that computes where the model and the processor differ."""
    if "looks" in c:
        return (f"Partly::differences({processor(c)}, {scope(c)}, {numbers(c['answers'])}, {loaded(c)}, {c['fault']}, {looks(c)}, {runs(c['memory'])}, "
                f"{runs([(a, bytes(n)) for a, n in c.get('unseen', [])])})")
    if c["stop"] is None:
        seen = f"Some({number(c['regs'][18])})" if c["scope"]["mxcsr"] else "None"
        return f"Observe::faultDifferences({processor(c)}, {numbers(c['answers'])}, {loaded(c)}, {c['fault']}, {seen}, {runs(c['memory'])})"
    regs = "[" + ", ".join(f"Change::mk({i}, {number(v)})" for i, v in sorted(c["regs"].items())) + "]" if c["regs"] else "Nil"
    seen = f"Seen(stop = {numbers(c['stop'])}, regs = {regs}, memory = {runs(c['memory'])})"
    return f"Observe::differences({processor(c)}, {scope(c)}, {numbers(c['answers'])}, {loaded(c)}, {seen})"


def theorem(name, c, same=True):
    """The claim that the model does as the processor did, or that it does not."""
    return f"theorem {name}: {differences(c)} == Nil {{ Refl() }}" if same else f"theorem {name}: List::isEmpty({differences(c)}) == false {{ Refl() }}"


def head(cases, more=""):
    """What a file with these cases starts with."""
    partly = any("looks" in c for c in cases)
    if partly:
        with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "partly.hthr")) as f:
            more = f.read() + "\n" + more
    chips = sorted({(processor(c), tested(c)) for c in cases})
    if len({name for name, _ in chips}) < len(chips):
        raise SystemExit("two processors have the same name")
    return ("".join(f"import x86::{m};\n" for m in sorted(IMPORTS + ["Std::BitVec"] * partly)) + "\n" + more
            + "\n".join(f"fn {name} → Tested {{ {chip} }}\n" for name, chip in chips))


def heather(path, *more, memory=12, seconds=900):
    env = dict(os.environ, MEMORY_GIB=str(memory), CPU_SECONDS=str(seconds))
    return subprocess.run([f"{REPO}/scripts/capped", f"{REPO}/target/release/heather", "check", path, "--root", f"{REPO}/lib",
                           "--cache", f"{REPO}/target/k1-cache", "--deny-axioms", *more], capture_output=True, text=True, env=env)


def prove(cases, same, jobs, size):
    """Whether Heather's kernel proves each case, or that it differs where `same` says no."""
    proved = [False] * len(cases)
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(jobs) as pool:
        def check(part):
            left = list(part)
            while left:
                path = os.path.join(folder, f"part{part[0]}.hthr")
                with open(path, "w") as f:
                    f.write(head([cases[i] for i in left]) + "\n".join(theorem(f"case{i}", cases[i], same[i]) for i in left) + "\n")
                r = heather(path)
                if not r.returncode:
                    done, left = left, []
                else:
                    m = re.search(r"^theorem case(\d+)", r.stdout + r.stderr, re.M)
                    if not m:
                        raise SystemExit(r.stdout[-2000:] + r.stderr[-2000:])
                    # A file is checked in order, so the theorems before this one are fine.
                    done, left = [i for i in left if i < int(m[1])], [i for i in left if i > int(m[1])]
                for i in done:
                    proved[i] = True
        list(pool.map(check, [range(i, min(i + size, len(cases))) for i in range(0, len(cases), size)]))
    return proved


def evaluate(cases, terms, jobs, size=100, width=640):
    """The list of numbers that each term computes, or None where that is too much work. The kernel
    computes them, but nothing is proved: this finds an answer that is not known yet."""
    pack = f"fn packed(xs: List<Nat>) → Nat {{ List::foldl(|v, x| (v * pow(2, {width})) + x, 1, xs) }}\n"
    out = [None] * len(cases)
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(jobs) as pool:
        def part(i):
            path = os.path.join(folder, f"part{i}")
            chosen = list(zip(cases, terms))[i:i + size]
            with open(path + ".hthr", "w") as f:
                f.write(head([c for c, _ in chosen], pack) + "\n".join(f"fn value{j} → Nat {{ packed({{ {t} }}) * 1 }}" for j, (_, t) in enumerate(chosen)) + "\n")
            r = heather(path + ".hthr", "--wire-out", path + ".k1")
            if r.returncode:
                raise SystemExit(r.stdout[-2000:] + r.stderr[-2000:])
            env = dict(os.environ, MEMORY_GIB="12", CPU_SECONDS="1500")
            shown = subprocess.run([f"{REPO}/scripts/capped", f"{REPO}/target/release/examples/evaluate", path + ".k1", str(len(chosen))],
                                   capture_output=True, text=True, env=env).stdout.splitlines()
            for j, text in enumerate(shown):
                if re.fullmatch("[0-9a-f]+", text):
                    n, xs = int(text, 16), []
                    while n > 1:
                        xs.append(n % 2 ** width)
                        n >>= width
                    out[i + j] = xs[::-1]
        list(pool.map(part, range(0, len(cases), size)))
    return out


def register(place, s):
    """What `Observe::view` has at this place in this scope, and how many bits of it a recording can have."""
    if place < FIRST_VECTOR:
        return {16: ("rip", 64), 17: ("flags", 22), 18: ("mxcsr", 16), 19: ("bases", 64), 20: ("bases", 64)}.get(place, ("register", 64))
    place -= FIRST_VECTOR + s["vecs"]
    return ("vector", s["vec_bits"]) if place < 0 else ("other", 64 if place < 8 else 80 if place < 16 else (8, 16, 16, 11, 64, 64)[place - 16])


def spoil(c, rng):
    """The same case with one thing that was seen changed, and what that was."""
    c = dict(c, regs=dict(c["regs"]), memory=list(c["memory"]))
    s, l = c["scope"], c["loaded"]
    kinds = ["stop", "memory"]
    if "looks" in c:
        kinds += ["look"] * 3 * bool(c["looks"])
    elif c["stop"] is not None:
        kinds += ["register", "register", "rip", "flags", "vector", "vector"] + (["bases"] if s["bases"] else []) + (["other"] if s["others"] else [])
    if s["mxcsr"] and "looks" not in c:
        kinds.append("mxcsr")
    what = rng.choice(kinds)
    unknown = {a + i for a, n in c.get("unseen", []) for i in range(n)}

    def flip(place, before, bits):
        c["regs"][place] = c["regs"].get(place, before) ^ (1 << rng.choice(bits))
    if what == "stop":
        if c["stop"] is None:
            c["fault"] = c["fault"] % 6 + 1
        else:
            c["stop"] = [6] if c["stop"] != [6] else []
    elif what == "memory":
        base, _, fill, rs = rng.choice(l["pages"])
        page = bytearray([fill]) * 4096
        for a, b in rs + c["memory"]:
            if a // 4096 == base // 4096:
                page[a - base:a - base + len(b)] = b
        at = rng.choice([i for i in [rng.randrange(4096)] + [a - base for a, _ in rs + c["memory"] if a // 4096 == base // 4096] if base + i not in unknown]
                        or [next(i for i in range(4096) if base + i not in unknown)])
        c["memory"].append((base + at, bytes([page[at] ^ (1 << rng.randrange(8))])))
    elif what == "look":
        i = rng.randrange(len(c["looks"]))
        place, unseen, v = c["looks"][i]
        what, width = register(place, s)
        v ^= 1 << rng.choice([b for b in range(width) if not unseen >> b & 1 and (place != 17 or s["flags"] >> b & 1)])
        c["looks"] = c["looks"][:i] + [(place, unseen, v)] + c["looks"][i + 1:]
    elif what == "register":
        i = rng.randrange(16)
        flip(i, l["gpr"][i], range(64))
    elif what == "rip":
        flip(16, l["rip"], range(12))
    elif what == "flags":
        flip(17, l["flags"] & s["flags"], [i for i in range(22) if s["flags"] >> i & 1])
    elif what == "mxcsr":
        flip(18, l["mxcsr"], range(16))
    elif what == "bases":
        i = rng.randrange(2)
        flip(19 + i, l["fs" if i == 0 else "gs"], range(47))
    elif what == "vector":
        i = rng.randrange(s["vecs"])
        flip(FIRST_VECTOR + i, l["vec"][i % len(l["vec"])] % 2 ** s["vec_bits"], range(s["vec_bits"]))
    else:
        i = rng.randrange(17)
        before = l["mask"][i % len(l["mask"])] if i < 8 else l["x87"][i - 8]
        flip(FIRST_VECTOR + s["vecs"] + i, before, range(64 if i < 8 else 80 if i < 16 else 8))
    return c, what


def spent():
    """Seconds of CPU used so far by the programs that were run."""
    u = resource.getrusage(resource.RUSAGE_CHILDREN)
    return u.ru_utime + u.ru_stime


def disassemble(codes, lengths=False):
    """What objdump makes of the first instruction in each of these, and with how many bytes."""
    with tempfile.NamedTemporaryFile(suffix=".bin") as f:
        f.write(b"".join(c[:48].ljust(64, b"\x90") for c in codes))
        f.flush()
        shown = subprocess.run(["objdump", "-D", "-z", "-b", "binary", "-mi386:x86-64", f"-Mintel,{ISA}", "--insn-width=16", f.name],
                               capture_output=True, text=True, check=True).stdout
    first = {}
    for m in re.finditer(r"^ *([0-9a-f]+):\t((?:[0-9a-f]{2} )+) *\t(.*)$", shown, re.M):
        if int(m[1], 16) % 64 == 0:
            first[int(m[1], 16) // 64] = (re.sub(r"\s*#.*", "", m[3]).strip(), len(m[2].split()))
    out = [first.get(i, ("(bad)", 0)) for i in range(len(codes))]
    return out if lengths else [t for t, _ in out]


PREFIX = re.compile(r"(rep[nz]*|lock|data16|addr32|rex[.\w]*|xacquire|xrelease|[cdefgs]s|notrack|bnd|\{\w+\})\s+")
FLOAT = r"v?(add|sub|mul|div|sqrt|min|max|addsub|h?add|hsub|dp|round|rndscale|rcp|rsqrt|rcp14|rsqrt14|range|reduce|getexp|getmant|scalef|fixupimm|fpclass|u?comi|cmp\w*)(p[sdh]|s[sdh])(x)?"
FAMILIES = [
    ("string instructions", r"cmps|lods|movs|scas|stos"),
    ("x87", r"f(?!xsave|xrstor).*|wait"),
    ("mask registers", r"k(add|and|andn|mov|not|or|ortest|shift[lr]|test|unpck|xor|xnor)[bwdq]+"),
    ("CRC32", r"crc32"),
    ("multiply and divide", r"mul|imul|div|idiv|mulx"),
    ("add, compare and logic", r"adc|add|and|cmp|dec|inc|neg|not|or|sbb|sub|test|xor|adcx|adox"),
    ("shifts and rotates", r"(rc|ro|sa|sh)[lr][xd]?"),
    ("bit manipulation", r"andn|bextr|bls\w+|bs[fr]|bt[crs]?|bzhi|[lt]zcnt|popcnt|pdep|pext"),
    ("flags and conditions", r"cl[cd]|cmc|st[cd]|pushf\w*|popf\w*|[ls]ahf|set\w+|cmov\w+"),
    ("jumps and calls", r"j\w+|call|ret|loop\w*"),
    ("atomic exchange", r"xadd|xchg|cmpxchg\w*"),
    ("moves and stack", r"mov|movabs|movzx|movsxd?|movbe|movnti|movdiri|movdir64b|lea|push\w?|pop\w?|enterw?|leavew?|xlat|bswap|c[bwd]\w+|cqo|nop|endbr\d+|[lms]fence|pause|prefetch\w+|(rd|wr)[fg]sbase|v?(ld|st)mxcsr|cldemote|clflush\w*|clwb"),
    ("AES, SHA, GFNI and carryless multiply", r"v?(aes|sha\d|p?gf2p8|pclmul).*"),
    ("text comparison", r"v?pcmp[ei]str\w+"),
    ("fused multiply-add", r"vf(c)?n?m(add|sub)\w+|vfc?maddc\w+|vfc?mulc\w+|vf\w*(add|sub)\w+"),
    ("conversion", r"v?cvt\w+"),
    ("gather, scatter and masked moves", r"v?p?(gather|scatter|maskmov)\w+"),
    ("floating-point arithmetic", FLOAT),
    ("vector integer, logic and moves", r"v?(p|and|andn|or|xor|mov|blend|shuf|unpck|insert|extract|broadcast|perm|test|zero|align|lddqu|mpsadbw|dbpsadbw|expand|compress|dpbf16|ternlog)\w*|vfpclass\w*|emms"),
]


def mnemonic(text):
    text = text + " "
    while m := PREFIX.match(text):
        text = text[m.end():]
    return text.split()[0] if text.split() else "(prefixes alone)"


def family(text):
    name = mnemonic(text)
    if re.search(r"\bmm[0-7]\b", text):
        return "MMX"
    return next((f for f, pattern in FAMILIES if re.fullmatch(pattern, name)), "invalid encodings" if name == "(bad)" else "other")


def opened(c):
    """The term for what was compared if each bit that the manual leaves open is clear, and then if each is set."""
    if "looks" in c:
        pieces = [(a + i, b[i:i + 64]) for a, b in c["memory"] for i in range(0, len(b), 64)]
        return f"Partly::open({processor(c)}, {scope(c)}, {numbers(c['answers'])}, {loaded(c)}, {looks(c)}, {runs(pieces)})"
    return "Nil" if c["stop"] is None else f"Observe::open({processor(c)}, {scope(c)}, {numbers(c['answers'])}, {loaded(c)})"


def bits_open(cases, jobs, size):
    """For each case how many of the bits seen the manual leaves open, or None."""
    return [None if v is None else sum((a ^ b).bit_count() for a, b in zip(v[:len(v) // 2], v[len(v) // 2:])) for v in evaluate(cases, list(map(opened, cases)), jobs, size)]


def judge(cases, jobs, size):
    """A verdict on each case, with what is behind it:

    agrees         Heather's kernel proved that nothing differs
    differs        it proved that something does. The second part is where, and how the model ended.
    not covered    the model says that it makes no claim about this
    undecided      too much work for one theorem, so nothing was proved. The second part is where it
                   differs as far as the kernel computed it with more steps, or None or a text."""
    where = evaluate(cases, [differences(c) for c in cases], jobs, size)
    known = [i for i, w in enumerate(where) if w is not None]
    proved = dict(zip(known, prove([cases[i] for i in known], [where[i] == [] for i in known], jobs, size)))
    out = [("agrees", "") if w == [] else ("differs", w) for w in where]
    odd = [i for i, w in enumerate(where) if w]
    ends = evaluate([cases[i] for i in odd], [f"let e = Observe::end({processor(cases[i])}, Fill::chip, {numbers(cases[i]['answers'])}, {loaded(cases[i])}); "
                                              f"Cons(Observe::faultKind(e.stop), Cons(List::length(e.stop), append(e.stop, Observe::view({scope(cases[i])}, e.regs))))" for i in odd], jobs, size)
    for i, e in zip(odd, ends):
        stop, view = e[2:2 + e[1]], e[2 + e[1]:]
        out[i] = ("not covered", "") if stop == [1002] else ("undecided", "too many instructions or requests") if stop in ([1003], [1005]) else ("differs", (where[i], e[0], stop, view))
    for i in range(len(cases)):
        if not proved.get(i):
            out[i] = ("undecided", where[i])
    return out


def table(rows, columns):
    """Counts by row and column, as a Markdown table."""
    count = collections.Counter(rows)
    names = sorted({r for r, _ in rows})
    out = ["| | " + " | ".join(columns) + " |", "|---" + "|---:" * len(columns) + "|"]
    for r in names + ["all"]:
        out.append(f"| {r} | " + " | ".join(str(sum(n for (a, b), n in count.items() if (r in (a, "all")) and b == col)) for col in columns) + " |")
    return "\n".join(out)


VERDICTS = ["agrees", "differs", "undecided", "not covered"]


def report(cases, verdicts):
    """Print what differs, and the counts by kind, by processor and by family."""
    for c, (v, why) in zip(cases, verdicts):
        if v != "agrees":
            print(f"{v}: {c['id']} {c['name']} {c['bytes'].hex()}")
            if v == "differs":
                places, kind, stop, view = why
                print(f"    stop: {kind if c['stop'] is None else stop}, seen {c['fault'] if c['stop'] is None else c['stop']}")
                looked = {p: (unseen, v) for p, unseen, v in c.get("looks", [])}
                for p in places:
                    if p in looked:
                        unseen, value = looked[p]
                        print(f"    register {p}: {view[p] & ~unseen:#x}, seen {value:#x}" + (f", without the bits {unseen:#x}" if unseen else ""))
                    elif p < 1000 and p < len(view):
                        print(f"    register {p}: {view[p]:#x}, seen {c['regs'][p]:#x}" if p in c["regs"] else f"    register {p}: {view[p]:#x}, seen unchanged")
                    elif p >= 2000:
                        print(f"    page {c['loaded']['pages'][p - 2000][0]:#x}")
            elif v == "undecided":
                print("    computed that nothing differs" if why == [] else f"    computed where it differs: {why}" if isinstance(why, list) else f"    {why or 'not computed'}")
    print(table([(c["kind"], v) for c, (v, _) in zip(cases, verdicts)], VERDICTS))
    if "processor" in cases[0]:
        print(table([(f"{c['kind']}, {c['processor']}", v) for c, (v, _) in zip(cases, verdicts)], VERDICTS))
    print(table([(c["family"], v) for c, (v, _) in zip(cases, verdicts)], VERDICTS))
    if left := [why for v, why in verdicts if v == "undecided"]:
        print(f"In {left.count([])} of the {len(left)} undecided cases the kernel computed that nothing differs. That is no theorem.")
    print(f"{spent():.0f} s of CPU")


def report_open(cases, jobs, size):
    """Count the bits that the manual leaves open among those that were compared."""
    seen = [n for n in bits_open(cases, jobs, size) if n]
    print(f"The manual leaves {sum(seen)} of the compared bits open, in {len(seen)} cases. The model's rules for this chip gave each of them a value.")


def report_spoiled(cases, rng, jobs, size):
    """Change one thing in each case, and see that no such case is proved."""
    spoiled = [spoil(c, rng) for c in cases]
    changed = [c for c, _ in spoiled]
    verdicts = judge(changed, jobs, size)
    rows = [(what, v) for (_, what), (v, _) in zip(spoiled, verdicts)]
    # In an undecided case it is enough that the kernel computed a difference.
    missed = [(c, what, v, why) for (c, what), (v, why) in zip(spoiled, verdicts) if v != "differs" and not (v == "undecided" and isinstance(why, list) and why)]
    for c, what, v, why in missed:
        print(f"{v}: {c['id']} {c['name']}, {what} changed. {why}")
    print(table(rows, VERDICTS))
    print(f"{len(missed)} changes were not noticed.")
    raise SystemExit(bool(missed))


def sample(path, about, cases, count, jobs, written_by):
    """Write `count` cases that agree, spread over the families, as a file for lib/x86/Tests."""
    some = spread(cases, count + 10)
    cases = [c for c, (v, _) in zip(some, judge(some, jobs, 30)) if v == "agrees"][:count]
    with open(path, "w") as f:
        f.write("".join(f"// {line}\n" if line else "//\n" for line in about + [f"Written by scripts/rattle-import/{written_by}."]) + head(cases))
        for i, c in enumerate(cases):
            f.write(f"\n// {c['name']}\n" + theorem(f"case{i}", c) + "\n")


def spread(cases, count):
    """At most `count` of them: going round the families, and in each round the ways to end."""
    families = collections.defaultdict(lambda: collections.defaultdict(list))
    for c in cases:
        families[c["family"]][c["fault"] or 0 if c["stop"] is None else (c["stop"] or [0])[0], c["kind"]].append(c)
    rows, out = [], []
    for _, groups in sorted(families.items()):
        groups, row = [g for _, g in sorted(groups.items())], []
        while groups:
            row += [g.pop(0) for g in groups]
            groups = [g for g in groups if g]
        rows.append(row)
    for at in range(max(map(len, rows))):
        out += [row[at] for row in rows if at < len(row)]
        if len(out) >= count:
            break
    return out[:count]
