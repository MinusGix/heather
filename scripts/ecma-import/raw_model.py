"""Read the floating and integer arms of the two byte-level conversions."""
import re

from element_table import TAGS, XREF
from references import Reader
from source import PARAMETER, RAW_READ, RAW_WRITE
from structured import require

FORMATS = {"float16": "half", "float32": "single", "float64": "double"}


def size(t):
    return f"the Element Size value specified in {XREF} for Element Type {t}"


def reversal(little, bs):
    return f"If {little} is *false*, reverse the order of the elements of {bs}."


def branch_binding(r, text, depth):
    # Each arm introduces its own local. The shared name must agree
    # across arms if it remains live at the join.
    name = r.bind(text, depth)
    r.bound.remove(name)
    return name


def load(r, t, little, lanes):
    bs = r.names["_rawBytes_"]
    width = r.bind(size(t))
    r.expect(reversal(little, bs))
    head = f"the byte elements of {bs} concatenated and interpreted as a"
    for _ in FORMATS:
        tag, = r.match(rf"If {t} is ~(float16|float32|float64)~, then")
        bits = tag[5:]
        v = branch_binding(r, f"{head} little-endian bit string encoding of an IEEE 754-2019 binary{bits} value", 1)
        r.expect(f"If {v} is a NaN, return *NaN*.", 1)
        r.expect(f"Return the Number value that corresponds to {v}.", 1)
        lanes.append(tag)
    r.expect(f"If IsUnsignedElementType({t}) is *true*, then")
    val = branch_binding(r, f"{head} bit string encoding of an unsigned little-endian binary number", 1)
    r.expect("Else,")
    r.expect(f"Let {val} be {head} bit string encoding of a binary little-endian "
             f"two's complement number of bit length {width} × 8.", 1)
    r.expect(f"If IsBigIntElementType({t}) is *true*, return the BigInt value that corresponds to {val}.")
    r.expect(f"Return the Number value that corresponds to {val}.")


def float_bytes(tag, value, bs):
    # Only the two narrower targets involve a rounding operation.
    fmt = f"IEEE 754-2019 binary{tag[5:]} format"
    action = (f"the {fmt} encoding of {value}" if tag == "float64" else
              f"the result of converting {value} to {fmt} using roundTiesToEven mode")
    return (f"Let {bs} be a List whose elements are the {int(tag[5:]) // 8} bytes that are {action}. "
            f"The bytes are arranged in little endian order. If {value} is *NaN*, {bs} may be set to any "
            f"implementation chosen {fmt} NaN encoding. An implementation must always choose the same encoding "
            "for each implementation distinguishable *NaN* value.")


def store(r, t, little, lanes):
    value = r.names["_value_"]
    bs = None
    for keyword in ("If", "Else if", "Else if"):
        tag, = r.match(rf"{keyword} {t} is ~(float16|float32|float64)~, then")
        line = r.take(1)
        if bs is None:
            label = re.match(r"Let (" + PARAMETER.pattern + ") be ", line)
            require(label and label[1] not in r.bound, "expected a fresh byte list")
            bs = label[1]
            r.bound.add(bs)
        require(line == float_bytes(tag, value, bs), f"unexpected {tag} encoding, rounding or NaN policy")
        lanes.append(tag)
    r.expect("Else,")
    n = r.bind(size(t), 1)
    op = r.bind(f"the abstract operation named in the “Conversion Operation” column of {XREF} for Element Type {t}", 1)
    integer = r.bind(f"ℝ(! {op}({value}))", 1)
    r.expect(f"If {integer} ≥ 0, then", 1)
    for sign in ("", "two's complement "):
        if sign:
            r.expect("Else,", 1)
        r.expect(f"Let {bs} be a List whose elements are the {n}-byte binary {sign}encoding of {integer}. "
                 "The bytes are ordered in little endian order.", 2)
    r.expect(reversal(little, bs))
    r.expect(f"Return {bs}.")
    return op


def read(rule):
    r = Reader(rule)
    t, little = r.names["_type_"], r.names["_isLittleEndian_"]
    lanes = []
    op = {RAW_READ: load, RAW_WRITE: store}[rule.clause](r, t, little, lanes)
    r.finish()
    require(set(lanes) == FORMATS.keys(), "expected each floating point arm exactly once")
    return lanes, op


def operation(rule, prefix=""):
    lanes, _ = read(rule)
    if rule.clause == RAW_READ:
        rows = "\n".join(f"        E{TAGS[tag]} => Interchange::read_{FORMATS[tag]}(bs)," for tag in lanes)
        return f"""fn ArrayElement::{prefix}from_raw_bytes(t: ArrayElement, raw: List<u8>, little: Bool) → Numeric {{
    let bs := RawBytes::order(little, raw);
    match t {{
{rows}
        _ => RawBytes::to_integer(t.row().size, t.is_unsigned(), t.is_bigint(), bs),
    }}
}}"""
    rows = "\n".join(f"        E{TAGS[tag]} => Interchange::write_{FORMATS[tag]}(v, nan.{FORMATS[tag]})," for tag in lanes)
    return f"""fn ArrayElement::{prefix}to_raw_bytes(
    t: ArrayElement,
    v: Numeric,
    little: Bool,
    nan: Interchange::Choices,
) → Option<List<u8>> {{
    let bs <- match t {{
{rows}
        _ => RawBytes::from_integer(t.row().size, t.row().conversion, v),
    }};
    Some(RawBytes::order(little, bs))
}}"""


def comparison(rule):
    candidate = operation(rule, "candidate_").replace("t.row()", "t.candidate_row()")
    if rule.clause == RAW_READ:
        proof = """theorem compare_raw_read(t: ArrayElement, bs: List<u8>, little: Bool):
    t.candidate_from_raw_bytes(bs, little) = t.from_raw_bytes(bs, little)
{
    match t { _ => Refl() }
}"""
    else:
        proof = """theorem compare_raw_write(t: ArrayElement, v: Numeric, little: Bool, nan: Interchange::Choices):
    t.candidate_to_raw_bytes(v, little, nan) = t.to_raw_bytes(v, little, nan)
{
    match t { _ => Refl() }
}"""
    return f"// {rule.label}\n{candidate}\n\n{proof}"
