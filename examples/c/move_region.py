"""Propose the blocks reachable after saving a non-null colon position.

The dependent fields of Gcc::Segments and Clang::Segments independently
require each relative offset and code sequence. The same offsets select
the bytes in the archive member and their addresses in machine memory.
"""


BLOCKS = {
    "single": ["before", "gcc"],
    "pair": ["check", "choose", "compare", "overlap", "cutoff", "wide",
             "transfer", "finish_word", "parity", "setup", "clang"],
}
OFFSETS = {
    ("single", "sysv"): (0, 65),
    ("single", "windows"): (0, 52),
    ("pair", "sysv"): (0, 33, 63, 88, 114, 511, 542, 568, 573, 617, 643),
    ("pair", "windows"): (0, 29, 60, 81, 107, 467, 498, 524, 535, 574, 590),
}
SELECT = "Object::Shift::Select"


def locate(shape, target, at, size):
    offsets = OFFSETS[shape, target]
    return dict(at=at - offsets[-1], extent=offsets[-1] + size,
                offsets=dict(zip(BLOCKS[shape], offsets, strict=True)))


def region(case):
    group = case["region"]
    begin, size = group["at"], group["extent"]
    return f"""    theorem range: tables.inside(abi, object, b"inet_pton6", {case["start"]}, {begin}, {size}) = Some(true) {{
        Refl()
    }}

    fn region → Object::Region(abi, object, b"inet_pton6", {size}) {{
        Object::Region::mk(tables, {case["start"]}, {begin}, index, named, range)
    }}"""


def piece(case, name):
    offset = case["region"]["offsets"][name]
    scope = "Object::Shift" if name in ("gcc", "clang") else SELECT
    return f"""    theorem part_{name}: region.Piece({offset}, {scope}::{name}(abi)) {{
        ⟨le_of_leb(Refl()), Refl(), Refl()⟩
    }}"""


def interface(case):
    if case["shape"] == "single":
        compiler = SELECT + "::Gcc"
        exit_pc = compiler + "::exit(abi, v.rip)"
    else:
        compiler = SELECT + "::Clang"
        exit_pc = compiler + "::pc(abi, v, " + compiler + "::Point::exit)"
    return compiler, exit_pc


def proof(case):
    names = BLOCKS[case["shape"]]
    text = [region(case), *(piece(case, name) for name in names)]
    parts = ", ".join("part_" + name for name in names)
    compiler, exit_pc = interface(case)
    text.append(f"""    theorem segments: {compiler}::Segments(abi, object, region) {{
        {compiler}::Segments::mk({parts})
    }}

    theorem guarded(
        own: Rights, v: View, sound: Rights::Sound(own),
        loaded: region.Loaded(own, v.rip),
        data: Object::Shift::Initial(own, v),
        ready: {compiler}::Ready(own, abi, data.addr(), data.g, data.n, v),
    ): Eventually(own, {SELECT}::Conforms(own, v, data, group, {exit_pc}), v) {{
        segments.implements(own, v, sound, loaded, data, ready, checked)
    }}""")
    return "\n\n".join(text)
