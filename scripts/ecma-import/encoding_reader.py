"""Read the scalar UTF-8 handler and the TextEncoder loops in the Encoding Standard."""
import re

from usv_reader import PINS as STRING_PINS
from web_source import capture, one, plain
from web_steps import algorithm, read, region, require

PINS = {
    "encoding": ("whatwg/encoding", "12e5ae955f719d0cbb597547af9e1c68b28db923", "encoding.bs",
                 "124274a16bb908a441d8191e6bb657206bde0b60369eb12a049be46395903ef7"),
    "infra": STRING_PINS["infra"],
}
ROW = re.compile(r"U\+([0-9A-F]+) to U\+([0-9A-F]+), inclusive (\d+) and (0x[0-9A-F]+)")


def handler(source):
    lines, items = algorithm(source, "<h4 id=utf-8-encoder ", "<p class=note>")
    values = read(items, {
        "1": "If codePoint is end-of-queue, then return finished.",
        "2": "If codePoint is an ASCII code point, then return a byte whose value is codePoint.",
        "3": re.compile("Let count and offset be based on the range codePoint is in: (?P<table>.+)"),
        "4": re.compile(r"Let bytes be a byte sequence whose first byte is "
                        r"\(codePoint >> \((?P<width>\d+) × count\)\) \+ offset\."),
        "5": "While count is greater than 0:",
        "5.1": re.compile(r"Let temp be codePoint >> \((?P<shift>\d+) × \(count − 1\)\)\."),
        "5.2": re.compile(r"Append to bytes (?P<prefix>0x[0-9A-F]+) \| \(temp & (?P<mask>0x[0-9A-F]+)\)\."),
        "5.3": "Decrease count by one.",
        "6": "Return bytes bytes, in order.",
    })
    table = values.pop("table")
    matches = list(ROW.finditer(table))
    require(" ".join(row[0] for row in matches), table, "UTF-8 switch")
    rows = [{"start": int(row[1], 16), "end": int(row[2], 16), "count": int(row[3]), "offset": int(row[4], 16)}
            for row in matches]
    require(values["width"], values.pop("shift"), "bits per continuation")
    return {"lines": lines, "ascii": "identity", "rows": rows,
            **{k: int(v, 0) for k, v in values.items()}}


def process(source):
    lines, items = algorithm(source, "id=concept-encoding-process>", "</div>")
    # Only handler results reachable from UTF-8 encoding of scalar values.
    read(items, {
        "1": "Assert: encoderDecoder is not an encoder instance or mode is not \"replacement\".",
        "2": "Assert: encoderDecoder is not a decoder instance or mode is not \"html\".",
        "3": "Assert: encoderDecoder is not an encoder instance or item is not a surrogate.",
        "4": "Let result be the result of running encoderDecoder's handler on input and item.",
        "5": "If result is finished:",
        "5.1": "Push end-of-queue to output.",
        "5.2": "Return result.",
        "6": "Otherwise, if result is one or more items:",
        "6.1": "Assert: encoderDecoder is not a decoder instance or result does not contain any surrogates.",
        "6.2": "Push result to output.",
        "7": re.compile(r'Otherwise, if result is an error, switch on mode and run the associated steps: '
                        r'.+ "fatal" Return result\.'),
        "8": "Return continue.",
    })
    return {"lines": lines, "input": "scalar or end", "bytes": "push and continue", "end": "finish"}


def encode(source):
    lines, items = algorithm(source, "<dfn method for=TextEncoder><code>encode(", "</div>")
    call = read(items, {
        "1": "Convert input to an I/O queue of scalar values.",
        "2": "Let output be the I/O queue of bytes « end-of-queue ».",
        "3": "While true:",
        "3.1": "Let item be the result of reading from input.",
        "3.2": re.compile(r'Let result be the result of processing an item with item, an instance of the '
                          r'(?P<codec>\S+) encoder, input, output, and "(?P<mode>\w+)"\.'),
        "3.3": "Assert: result is not an error. The UTF-8 encoder cannot return error.",
        "3.4": ("If result is finished, then return the result of creating a Uint8Array object given output "
                "and this's relevant realm."),
    })
    return {"lines": lines, "output": "Uint8Array", **call}


def into(source):
    lines, items = algorithm(source, "<dfn method for=TextEncoder><code>encodeInto(", "<div class=example id=example-textencoder-encodeinto>")
    values = read(items, {
        "1": "Let read be 0.",
        "2": "Let written be 0.",
        "3": "Let encoder be an instance of the UTF-8 encoder.",
        "4": ("Let unused be the I/O queue of scalar values « end-of-queue ». The handler algorithm "
              "invoked below requires this argument, but it is not used by the UTF-8 encoder."),
        "5": "Convert source to an I/O queue of scalar values.",
        "6": "While true:",
        "6.1": "Let item be the result of reading from source.",
        "6.2": "Let result be the result of running encoder's handler on unused and item.",
        "6.3": "If result is finished, then break.",
        "6.4": "Otherwise:",
        "6.4.1": re.compile(r"If destination's byte length − written is (?P<test>.+) the number of bytes in result:"),
        "6.4.1.1": re.compile(r"If item is greater than U\+(?P<boundary>[A-F0-9]+), "
                              r"then increment read by (?P<long>\d+)\."),
        "6.4.1.2": re.compile(r"Otherwise, increment read by (?P<short>\d+)\."),
        "6.4.1.3": ("Write the bytes in result into destination, with startingOffset set to written. See the "
                    "warning for SharedArrayBuffer objects above."),
        "6.4.1.4": "Increment written by the number of bytes in result.",
        "6.4.2": "Otherwise, break.",
        "7": ("Return «[ \"{{TextEncoderEncodeIntoResult/read}}\" → read, "
              "\"{{TextEncoderEncodeIntoResult/written}}\" → written ]»."),
    })
    return {"lines": lines, "test": values["test"], "boundary": int(values["boundary"], 16),
            "long": int(values["long"]), "short": int(values["short"]), "partial": "break",
            "write": "all at written"}


def interface(source):
    lines, raw = region(source, "dictionary TextEncoderEncodeIntoResult {", "</pre>")
    declaration = plain(raw)
    require(declaration, "dictionary TextEncoderEncodeIntoResult { unsigned long long read; "
            "unsigned long long written; }; [Exposed=*] interface TextEncoder { constructor(); "
            '[NewObject] Uint8Array encode(optional USVString input = ""); '
            "TextEncoderEncodeIntoResult encodeInto(USVString source, [AllowShared] Uint8Array destination); "
            "}; TextEncoder includes TextEncoderCommon;", "TextEncoder signatures")
    return {"lines": lines, "source": "USVString", "defaultInput": "", "destination": "Uint8Array",
            "counts": "unsigned long long"}


def encoding(source):
    return {"interface": interface(source), "handler": handler(source), "process": process(source),
            "encode": encode(source), "encodeInto": into(source)}


def ascii_range(source):
    lines, raw = region(source, "<dfn export>ASCII code point</dfn>", "\n\n")
    bounds = one(r"^ASCII code point is a code point in the range U\+([A-F0-9]+) NULL "
                 r"to U\+([A-F0-9]+) DELETE, inclusive\.$", plain(raw), "ASCII bounds")
    return {"lines": lines, "ascii": [int(code, 16) for code in bounds.groups()]}


def extract(inputs):
    return capture(inputs, PINS, {"encoding": encoding, "infra": ascii_range})
