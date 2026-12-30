"""Selected opaque-path and form serialization rules, with default UTF-8."""
import re

import url_sets
from encoding_reader import PINS as BYTE_PINS
from url_reader import PINS as QUERY_PINS
from web_source import capture
from web_steps import algorithm, read, require

PINS = {"url": QUERY_PINS["url"], **BYTE_PINS}


def state(text):
    lines, items = algorithm(text, "id=cannot-be-a-base-url-path-state>", '<dt><dfn export for="basic URL parser" id=query-state>')
    values = read(items, {
        "1": re.compile(r"If c is U\+(?P<query>[0-9A-F]+) \(\?\), then set url's query to the empty "
                        r"string and state to query state\."),
        "2": re.compile(r"Otherwise, if c is U\+(?P<fragment>[0-9A-F]+) \(#\), then set url's fragment "
                        r"to the empty string and state to fragment state\."),
        "3": re.compile(r"Otherwise, if c is U\+(?P<space>[0-9A-F]+) SPACE:"),
        "3.1": "Invalid-URL-unit validation error.",
        "3.2": re.compile(r"If remaining starts with U\+(?P<beforeQuery>[0-9A-F]+) \(\?\) or "
                          r"U\+(?P<beforeFragment>[0-9A-F]+) \(#\), then append "
                          r"\"(?P<final>%[0-9A-F]{2})\" to url's path\."),
        "3.3": re.compile(r"Otherwise, append U\+(?P<literal>[0-9A-F]+) SPACE to url's path\."),
        "4": "Otherwise, if c is not the EOF code point:",
        "4.1": "If c is not a URL code point and not U+0025 (%), invalid-URL-unit validation error.",
        "4.2": ("If c is U+0025 (%) and remaining does not start with two ASCII hex digits, "
                "invalid-URL-unit validation error."),
        "4.3": ("UTF-8 percent-encode c using the C0 control percent-encode set and append the result to "
                "url's path."),
    })
    final = values.pop("final")
    return {"lines": lines, "final": final, "invalid": "report and append", "set": "c0",
            **{k: int(v, 16) for k, v in values.items()}}


def escaped(text):
    lines, items = algorithm(text, "<dfn for=string>percent-encode after encoding</dfn>", "<p class=note>Of the possible")
    values = read(items, {
        "1": ("Assert: encoding is UTF-8 or percentEncodeSet is special-query percent-encode set or "
              "application/x-www-form-urlencoded percent-encode set."),
        "2": ("Let spaceAsPlus be true if percentEncodeSet is application/x-www-form-urlencoded "
              "percent-encode set; otherwise false."),
        "3": "Let encoder be the result of getting an encoder from encoding.",
        "4": "Let inputQueue be input converted to an I/O queue.",
        "5": "Let output be the empty string.",
        "6": ("Let potentialError be 0. This needs to be a non-null value to initiate the subsequent "
              "while loop."),
        "7": "While potentialError is non-null:",
        "7.1": "Let encodeOutput be an empty I/O queue.",
        "7.2": ("Set potentialError to the result of running encode or fail with inputQueue, encoder, and "
                "encodeOutput."),
        "7.3": "For each byte of encodeOutput converted to a byte sequence:",
        "7.3.1": re.compile(r"If spaceAsPlus is true and byte is (?P<space>0x[0-9A-F]+) \(SP\), then "
                            r"append U\+(?P<plus>[0-9A-F]+) \(\+\) to output and continue\."),
        "7.3.2": "Let isomorph be a code point whose value is byte's value.",
        "7.3.3": "Assert: percentEncodeSet includes all non-ASCII code points.",
        "7.3.4": "If isomorph is not in percentEncodeSet, then append isomorph to output.",
        "7.3.5": "Otherwise, percent-encode byte and append the result to output.",
        "7.4": ("If potentialError is non-null, then append \"%26%23\", followed by the shortest sequence of "
                "ASCII digits representing potentialError in base ten, followed by \"%3B\", to output. This "
                "can happen when encoding is not UTF-8."),
        "8": "Return output.",
    })
    return {"lines": lines, "spaceAsPlus": url_sets.FORM, "outside": "copy", "inside": "percent-encode",
            **{k: int(v, 16) for k, v in values.items()}}


def serialize(text):
    lines, data = url_sets.paragraph(text, "<dfn export id=concept-urlencoded-serializer", "<ol>")
    require(data, "application/x-www-form-urlencoded serializer, given tuples (a list of name-value tuples) "
            "and encoding (an encoding) with default UTF-8, runs these steps. They return an ASCII string.",
            "form serializer signature")
    body, items = algorithm(text, 'id=concept-urlencoded-serializer lt="urlencoded serializer">', "</div>")
    values = read(items, {
        "1": "Set encoding to the result of getting an output encoding from encoding.",
        "2": "Let output be the empty string.",
        "3": "For each tuple of tuples:",
        "3.1": "Assert: tuple's name and tuple's value are scalar value strings.",
        "3.2": ("Let name be the result of running percent-encode after encoding with encoding, tuple's "
                "name, and the application/x-www-form-urlencoded percent-encode set."),
        "3.3": ("Let value be the result of running percent-encode after encoding with encoding, tuple's "
                "value, and the application/x-www-form-urlencoded percent-encode set."),
        "3.4": re.compile(r"If output is not the empty string, then append U\+(?P<join>[0-9A-F]+) \(&\) "
                          r"to output\."),
        "3.5": re.compile(r"Append name, followed by U\+(?P<equals>[0-9A-F]+) \(=\), followed by value, "
                          r"to output\."),
        "4": "Return output.",
    })
    location, behavior = url_sets.paragraph(text, "<dfn for=URLSearchParams>stringification behavior</dfn>")
    require(behavior, "stringification behavior steps are to return the serialization of this's list.",
            "stringifier")
    return {"lines": [lines[0], body[1]], "stringifier": location, "default": "UTF-8", "order": "name then value",
            **{k: int(v, 16) for k, v in values.items()}}


def update(text):
    lines, items = algorithm(text, "id=concept-urlsearchparams-update>", "</div>")
    read(items, {
        "1": "If query's URL object is null, then return.",
        "2": "Let serializedQuery be the serialization of query's list.",
        "3": "If serializedQuery is the empty string, then set serializedQuery to null.",
        "4": "Set query's URL object's URL's query to serializedQuery.",
    })
    return {"lines": lines, "detached": "return", "field": "query", "empty": "null"}


def path(text):
    lines, items = algorithm(text, 'URL path serializing">URL path serializer</dfn>', "</div>")
    read(items, {
        "1": "Let path be urlOrPath's path if urlOrPath is a URL; otherwise urlOrPath.",
        "2": "If path is a URL path segment, then return path.",
        "3": "Let output be the empty string.",
        "4": "For each segment of path: append U+002F (/) followed by segment to output.",
        "5": "Return output.",
    })
    location, getter = url_sets.paragraph(text, "<dfn attribute for=URL><code>pathname</code>", "</div>")
    require(getter, "pathname getter steps are to return the result of URL path serializing this's URL.", "pathname")
    return {"lines": lines, "getter": location, "opaque": "return path"}


def percent(text):
    lines, data = url_sets.paragraph(text, "<dfn for=byte id=percent-encode>", "</div>")
    match = re.fullmatch(r"percent-encode byte \(a byte\), return a string consisting of U\+([0-9A-F]+) "
                         r"\(%\), followed by two ASCII upper hex digits representing byte\.", data)
    if not match:
        raise ValueError("unexpected percent-encoding rule")
    scalar, data = url_sets.paragraph(text, '<dfn for="code point" id=utf-8-percent-encode>', "</div>")
    require(data, "UTF-8 percent-encode scalarValue (a scalar value) given percentEncodeSet, return the result "
            "of running percent-encode after encoding with UTF-8, scalarValue as a string, and percentEncodeSet.",
            "UTF-8 percent-encoding")
    return {"lines": lines, "scalar": scalar, "mark": int(match[1], 16), "hex": "upper", "digits": 2}


def url(text):
    return {"points": url_sets.url_points(text), "sets": url_sets.sets(text), "state": state(text),
            "percent": percent(text), "escaped": escaped(text), "serialize": serialize(text),
            "path": path(text), "update": update(text)}


def encoding(text):
    output, items = algorithm(text, "<dfn export>get an output encoding</dfn>", "<p class=note>The <a>get an output")
    read(items, {
        "1": "If encoding is replacement or UTF-16BE/LE, then return UTF-8.",
        "2": "Return encoding.",
    })
    fatal, items = algorithm(text, "<dfn export>encode or fail</dfn>", "<div class=note id=pit-of-iso-2022-jp>")
    read(items, {
        "1": ("Let potentialError be the result of processing a queue with encoder, ioQueue, output, and "
              "\"fatal\"."),
        "2": "Push end-of-queue to output.",
        "3": "If potentialError is an error, then return error's code point's value.",
        "4": "Return null.",
    })
    return {"output": output, "encodeOrFail": fatal, "utf8": "unchanged", "mode": "fatal"}


def extract(inputs):
    return capture(inputs, PINS, {"url": url, "infra": url_sets.infra, "encoding": encoding})
