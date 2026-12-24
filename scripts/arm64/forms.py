"""The instructions that cases.py tries: what one writes in assembly, and nothing about what it does.

Written from the syntax in Arm's manual. No model has a say in this list. The assembler turns
the text into bytes. So if a model decodes the bytes into something else, that shows.

`<add|sub>` is one of these words, and `{name:kind}` an operand:

    r, rs           a register, 32 or 64 bits for all of them together. Number 31 is xzr in
                    `r` and sp in `rs`
    x, xs, w        the same with a fixed width
    0..4095         a number, and `0..32760/8` a multiple of 8
    shift           0 to 31, or to 63 with 64 bits
    bits            a constant that `and` can hold: a row of ones, turned and repeated
    cond            a condition
    to19            a place to jump to, as far as 19 bits reach in steps of 4 bytes. `to19/1`
                    has steps of 1, and `to21/4096` of a page
    window          a place in the memory of the case, for loads that name an address

The names matter for `writes` below: `d` is written, and so are `t` and `t2` by a load.
Not in the list: anything atomic, exclusive or ordered, ldtr and its like, pointer signatures,
system registers, crc32, whatever came after Armv8.0, floating point and vectors.
"""
import re

CONDITIONS = "eq ne hs lo mi pl vs vc hi ls ge lt gt le al".split()

WORDS = """
<add|adds|sub|subs> {d:r}, {n:r}, {m:r}, <lsl|lsr|asr> #{s:shift}
<add|sub> {d:rs}, {n:rs}, #{i:0..4095}
<add|sub> {d:rs}, {n:rs}, #{i:0..4095}, lsl #12
<adds|subs> {d:r}, {n:rs}, #{i:0..4095}
<adds|subs> {d:r}, {n:rs}, #{i:0..4095}, lsl #12
<add|sub> {d:xs}, {n:xs}, {m:w}, <uxtb|uxth|uxtw|sxtb|sxth|sxtw> #{s:0..4}
<add|sub> {d:xs}, {n:xs}, {m:x}, <uxtx|sxtx> #{s:0..4}
<add|sub> {d:ws}, {n:ws}, {m:w}, <uxtb|uxth|uxtw|uxtx|sxtb|sxth|sxtw|sxtx> #{s:0..4}
<adds|subs> {d:x}, {n:xs}, {m:w}, <uxtb|uxth|uxtw|sxtb|sxth|sxtw> #{s:0..4}
<adds|subs> {d:x}, {n:xs}, {m:x}, <uxtx|sxtx> #{s:0..4}
<adds|subs> {d:w}, {n:ws}, {m:w}, <uxtb|uxth|uxtw|uxtx|sxtb|sxth|sxtw|sxtx> #{s:0..4}
<adc|adcs|sbc|sbcs> {d:r}, {n:r}, {m:r}
<and|ands|bic|bics|orr|orn|eor|eon> {d:r}, {n:r}, {m:r}, <lsl|lsr|asr|ror> #{s:shift}
<and|orr|eor> {d:rs}, {n:r}, #{i:bits}
ands {d:r}, {n:r}, #{i:bits}
<movz|movn|movk> {d:x}, #{i:0..65535}, lsl #{s:0..48/16}
<movz|movn|movk> {d:w}, #{i:0..65535}, lsl #{s:0..16/16}
<lslv|lsrv|asrv|rorv> {d:r}, {n:r}, {m:r}
<ubfm|sbfm|bfm> {d:r}, {n:r}, #{a:shift}, #{b:shift}
extr {d:r}, {n:r}, {m:r}, #{s:shift}
<madd|msub> {d:r}, {n:r}, {m:r}, {a:r}
<smaddl|smsubl|umaddl|umsubl> {d:x}, {n:w}, {m:w}, {a:x}
<smulh|umulh> {d:x}, {n:x}, {m:x}
<sdiv|udiv> {d:r}, {n:r}, {m:r}
<csel|csinc|csinv|csneg> {d:r}, {n:r}, {m:r}, {c:cond}
<ccmp|ccmn> {n:r}, {m:r}, #{f:0..15}, {c:cond}
<ccmp|ccmn> {n:r}, #{i:0..31}, #{f:0..15}, {c:cond}
<clz|cls|rbit|rev|rev16> {d:r}, {n:r}
rev32 {d:x}, {n:x}
adr {d:x}, {o:to21/1}
adrp {d:x}, {o:to21/4096}
nop
"""

BRANCHES = """
<b|bl> {o:to26}
b.{c:cond} {o:to19}
<cbz|cbnz> {t:r}, {o:to19}
<tbz|tbnz> {t:x}, #{i:32..63}, {o:to14}
<tbz|tbnz> {t:w}, #{i:0..31}, {o:to14}
<br|blr|ret> {n:x}
"""


def accesses():
    """Loads and stores: each name with each way to say the address that it has."""
    for names, registers, size in [("ldr|str", "x", 8), ("ldr|str", "w", 4), ("ldrh|strh", "w", 2), ("ldrb|strb", "w", 1),
                                   ("ldrsw", "x", 4), ("ldrsh", "x", 2), ("ldrsh", "w", 2), ("ldrsb", "x", 1), ("ldrsb", "w", 1)]:
        plain = f"<{names}> {{t:{registers}}}"
        scale = size.bit_length() - 1
        yield f"{plain}, [{{n:xs}}, #{{i:0..{4095 * size}/{size}}}]"
        yield f"{plain}, [{{n:xs}}, #{{i:-256..255}}]!"
        yield f"{plain}, [{{n:xs}}], #{{i:-256..255}}"
        yield f"{plain}, [{{n:xs}}, {{m:x}}, <lsl|sxtx> #{scale}]"
        yield f"{plain}, [{{n:xs}}, {{m:w}}, <uxtw|sxtw> #{scale}]"
        if size > 1:
            yield f"{plain}, [{{n:xs}}, {{m:x}}]"
            yield f"{plain}, [{{n:xs}}, {{m:w}}, <uxtw|sxtw>]"
        yield re.sub("(ld|st)r", r"\1ur", plain) + ", [{n:xs}, #{i:-256..255}]"
    for names, registers, size in [("ldp|stp", "x", 8), ("ldp|stp", "w", 4), ("ldpsw", "x", 4)]:
        plain, far = f"<{names}> {{t:{registers}}}, {{t2:{registers}}}", f"{{i:{-64 * size}..{63 * size}/{size}}}"
        yield f"{plain}, [{{n:xs}}, #{far}]"
        yield f"{plain}, [{{n:xs}}, #{far}]!"
        yield f"{plain}, [{{n:xs}}], #{far}"
        if names != "ldpsw":
            yield f"{plain}, [{{n:xs}}, #{far}]".replace("ldp|stp", "ldnp|stnp")
    yield "ldr {t:x}, {o:window}"
    yield "ldr {t:w}, {o:window}"
    yield "ldrsw {t:x}, {o:window}"


def lines(text):
    return [line for line in text.splitlines() if line]


FORMS = {"words": lines(WORDS), "branches": lines(BRANCHES), "loads and stores": list(accesses())}


# ## What the text alone says
#
# These follow from how an instruction is written. They are few, but they need no model.

SETS_FLAGS = {"adds", "subs", "adcs", "sbcs", "ands", "bics", "ccmp", "ccmn"}


def name(text):
    return text.split()[0]


def jumps(text):
    return bool(re.fullmatch(r"b|bl|b\.\w+|cbn?z|tbn?z|br|blr|ret", name(text)))


def loads(text):
    return name(text).startswith("ld")


def stores(text):
    return name(text).startswith("st")


def size(text):
    """How many bytes a load or store touches."""
    word, wide = name(text), " x" in text.split(",")[0]
    if re.fullmatch(r"(ld|st)n?p", word):
        return 16 if wide else 8
    if word == "ldpsw":
        return 8
    for ending, bytes_ in [("sw", 4), ("h", 2), ("b", 1)]:
        if word.endswith(ending):
            return bytes_
    return 8 if wide else 4


def writes(text):
    """The registers that may be different afterwards, as they are written."""
    word, rest = name(text), text.partition(" ")[2]
    if word in ("bl", "blr"):
        return {"x30"}
    if jumps(text) or word in ("nop", "ccmp", "ccmn"):
        return set()
    out = set()
    if loads(text):
        out |= set(rest.split("[")[0].replace(" ", "").split(",")[:2 if "p" in word else 1])
    elif not stores(text):
        out.add(rest.split(",")[0])
    base = re.search(r"\[(\w+)(\]|.*\]!)", rest)
    if base and re.search(r"\]!|\], ", rest):
        out.add(base[1])
    return out - {"xzr", "wzr"}
