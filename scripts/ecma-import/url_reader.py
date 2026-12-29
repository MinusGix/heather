"""Parse the detached URLSearchParams operations and their web dependencies."""
import re

from usv_reader import PINS as STRING_PINS
from web_source import capture, plain

PINS = {
    "url": ("whatwg/url", "a08ef586d5425254f5555838ab91ef80445b5843", "url.bs",
            "9fc1b9a9856e604f4c0ed0c8dba47b7fa3f475ff7f7833c9e8bd1a4664f6d823"),
    "infra": STRING_PINS["infra"],
    "webidl": STRING_PINS["webidl"],
}


def region(source, anchor, end):
    """Return inclusive line numbers and the complete anchored fragment."""
    if source.count(anchor) != 1:
        raise ValueError(f"expected one occurrence of {anchor}")
    i = source.index(anchor)
    j = source.index(end, i + len(anchor))
    return [source.count("\n", 0, i) + 1, source.count("\n", 0, j) + 1], source[i:j]


def require(actual, expected, label):
    if actual != expected:
        raise ValueError(f"unexpected {label}: {actual!r}")


def interface(text):
    lines, block = region(text, "interface URLSearchParams {", "</pre>")
    declarations = plain(block).removeprefix("interface URLSearchParams { ").split("; ")
    constructor, attribute, *methods, iterable, stringifier, tail = declarations
    if not constructor.startswith("constructor("):
        raise ValueError("expected a constructor")
    require([attribute, iterable, stringifier, tail], [
        "readonly attribute unsigned long size", "iterable<USVString, USVString>", "stringifier", "};"
    ], "URLSearchParams interface")
    signatures = {"size": ("unsigned long", [])}
    for declaration in methods:
        match = re.fullmatch(r"(undefined|boolean|USVString\?|sequence<USVString>) (\w+)\((.*)\)", declaration)
        if not match or match[2] in signatures:
            raise ValueError(f"unknown or duplicate declaration {declaration}")
        arguments = []
        for item in match[3].split(", ") if match[3] else ():
            arg = re.fullmatch(r"(optional )?USVString (name|value)", item)
            if not arg:
                raise ValueError(f"unsupported argument {item}")
            arguments.append(("optional " if arg[1] else "") + arg[2])
        signatures[match[2]] = (match[1], arguments)
    return lines, signatures


# Each instruction records the projections, branch and order in the source.
# Compile only complete instructions. A missing Update, a swapped tuple,
# or an unchecked new condition must not select an existing translation.
INSTRUCTIONS = {
    "The size getter steps are to return this's list's size.": "length",
    "Append (name, value) to this's list.": "append name value",
    "If value is given, then remove all tuples whose name is name and value is value "
    "from this's list.": "given: remove all by name value",
    "Otherwise, remove all tuples whose name is name from this's list.": "else: remove all by name",
    "the value of the first tuple whose name is name in this's list, "
    "if there is such a tuple; otherwise null.": "first value by name or null",
    "the values of all tuples whose name is name in this's list, in list order; "
    "otherwise the empty sequence.": "all values by name in order",
    "If value is given and there is a tuple whose name is name and value is value in "
    "this's list, then return true.": "given: exists by name value",
    "If value is not given and there is a tuple whose name is name in this's list, "
    "then return true.": "missing: exists by name",
    "Return false.": "false",
    "If this's list contains any tuples whose name is name, then set the value of "
    "the first such tuple to value and remove the others.": "replace first by name and remove rest",
    "Otherwise, append (name, value) to this's list.": "else: append name value",
    "Set this's list to the result of sorting in ascending order this's list, with |a| "
    "being less than |b| if |a|'s name is code unit less than |b|'s name.": "ascending by name code units",
    "Update this.": "update",
}


def algorithm(text, name, args):
    kind, code = ("attribute", "size") if name == "size" else ("method", name + "(")
    lines, source = region(text, f"<p>The <dfn {kind} for=URLSearchParams><code>{code}", "</div>")
    steps = [plain(part) for part in source.split("<li>")]
    if kind == "method":
        parameters = ", ".join(arg.removeprefix("optional ") for arg in args)
        heading = f"The {name}({parameters}) method steps are"
        if len(steps) > 1:
            require(steps.pop(0), heading + ":", name)
            require((source.count("<ol>"), source.count("</ol>")), (1, 1), name)
        else:
            prefix = heading + " to return "
            if not steps[0].startswith(prefix):
                raise ValueError(f"expected a return in {name}")
            steps[0] = steps[0][len(prefix):]
    for step in steps:
        if step not in INSTRUCTIONS:
            raise ValueError(f"unknown {name} step: {step}")
    return lines, [INSTRUCTIONS[step] for step in steps]


def url(text):
    api, methods = interface(text)
    slots, state = region(text, "<p>A {{URLSearchParams}} object has an associated:", "</ul>")
    require(plain(state), "A {{URLSearchParams}} object has an associated: list: a list of tuples each "
            "consisting of a name and a value, initially empty. URL object: null or a {{URL}} object, "
            "initially null.", "slots")
    update, guard = region(text, "<p>To <dfn for=URLSearchParams id=concept-urlsearchparams-update>", "<li><p>Let")
    require(plain(guard), "To update query (a {{URLSearchParams}} object): "
            "If query's URL object is null, then return.", "detached update")
    rules = {}
    for name, (result, args) in methods.items():
        lines, steps = algorithm(text, name, args)
        rules[name] = {"lines": lines, "result": result, "params": args, "steps": steps}
    pairs, order = region(text, "<p>The <a>value pairs to iterate over</a> are", "\n\n")
    require(plain(order), "The value pairs to iterate over are this's list's tuples with the key being the "
            "name and the value being the value.", "iteration order")
    return {"interface": api, "slots": slots, "update": update, "pairs": pairs,
            "initial": ["empty", "null"], "detachedUpdate": "return", "iterable": ["name", "value"],
            "argumentType": "USVString", "rules": rules}


def infra(text):
    prefix, pre = region(text, "<p>A <a>string</a> <var>potentialPrefix</var> is a <dfn export>", "\n</ol>")
    require([plain(p) for p in pre.split("<li>")][1:], [
        "Let i be 0.", "While true:",
        "If i is greater than or equal to potentialPrefix's length, then return true.",
        "If i is greater than or equal to input's length, then return false.",
        "Let potentialPrefixCodeUnit be the ith code unit of potentialPrefix.",
        "Let inputCodeUnit be the ith code unit of input.",
        "Return false if potentialPrefixCodeUnit is not inputCodeUnit.", "Set i to i + 1."
    ], "prefix")
    less, order = region(text, "<p>A <a>string</a> <var>a</var> is <dfn export>code unit less than", "</ol>")
    require([plain(p) for p in order.split("<li>")][1:], [
        "If b is a code unit prefix of a, then return false.",
        "If a is a code unit prefix of b, then return true.",
        "Let n be the smallest index such that the nth code unit of a is different from the nth code unit of b. "
        "(There has to be such an index, since neither string is a prefix of the other.)",
        "If the nth code unit of a is less than the nth code unit of b, then return true.", "Return false."
    ], "code unit order")
    sorting, rule = region(text, '<p>To <dfn export for=list,stack,queue,set lt="sort in ascending order|', "\n\n")
    require(plain(rule), "To sort in ascending order |list| (a list), given |lessThanAlgo| (a less than algorithm), "
            "is to create a new list |sorted|, containing the same items as |list| but sorted so that according to "
            "|lessThanAlgo|, no item is less than the one preceding it, if any. For items that sort the same "
            "(i.e., for which |lessThanAlgo| returns false for both comparisons), their relative order in "
            "|sorted| must be the same as it was in |list|.", "stable ordering")
    return {"prefix": prefix, "less": less, "sort": sorting,
            "compare": ["proper prefix", "first unequal unit"],
            "requires": ["permutation", "nondecreasing", "stable ties"]}


def numbered(source, start, end):
    """Parse a contiguous block of Bikeshed steps. Keep the nesting visible."""
    lines, block = region(source, start, end)
    steps = re.split(r"(?m)^([ ]*)1\.  ", block)
    if steps[0] or len(steps) == 1:
        raise ValueError("expected a complete block of steps")
    result = []
    for level, clause in zip(steps[1::2], steps[2::2], strict=True):
        if len(level) % 4:
            raise ValueError("unexpected indentation")
        statement = re.split(r"\n\s*Note: ", clause, 1)[0]
        words = re.sub(r"\[=([^=]+)=\]", lambda m: m[1].split("|")[-1].split("/")[-1], plain(statement))
        result.append("  " * (len(level) // 4 - 1) + words)
    return lines, result


def reached(steps, dead):
    """Keep guards but skip their bodies for the unique non-variadic signatures."""
    skip = None
    for step in steps:
        depth = len(step) - len(step.lstrip())
        if skip is not None and depth > skip:
            continue
        skip = depth if step.strip() in dead else None
        yield step


def webidl(text):
    effective, signatures = numbered(text, "        1.  Let |arguments| be the [=list=] of arguments |X|", "</div>")
    variadic = "If |X| is declared to be variadic, then:"
    require(list(reached(signatures, {variadic})), [
        "  Let |arguments| be the list of arguments |X| is declared to take.",
        "  Let |n| be the size of |arguments|.",
        "  Let |types| be a type list.",
        "  Let |optionalityValues| be an optionality list.",
        "  For each |argument| in |arguments|:",
        "    Append the type of |argument| to |types|.",
        '    Append "variadic" to |optionalityValues| if |argument| is a final, variadic argument, '
        '"optional" if |argument| is optional, and "required" otherwise.',
        "  Append the tuple (|X|, |types|, |optionalityValues|) to |S|.",
        "  " + variadic,
        "  Let |i| be |n| − 1.",
        "  While |i| ≥ 0:",
        '    If |arguments|[|i|] is not optional (i.e., it is not marked as "optional" and is not '
        'a final, variadic argument), then break.',
        "    Let |t| be a type list.",
        "    Let |o| be an optionality list.",
        "    For each |j| in the range 0 to |i|, exclusive:",
        "      Append |types|[|j|] to |t|.",
        "      Append |optionalityValues|[|j|] to |o|.",
        "    Append the tuple (|X|, |t|, |o|) to |S|.",
        "    Set |i| to |i| − 1.",
        "Return |S|."
    ], "effective overloads")

    resolution, steps = numbered(text, "    1.  Let |maxarg| be the length of the longest type list", "</div>")
    # After filtering by arity, there is either a TypeError or exactly one
    # entry. The distinguishing index stays at -1 while i starts at zero.
    guards = ["While |i| < |d|:", "If |i| = |d|, then:", "If |i| = |d| and |method| is not undefined, then"]
    require(list(reached(steps, guards)), [
        "Let |maxarg| be the length of the longest type list of the entries in |S|.",
        "Let |n| be the size of |args|.",
        "Initialize |argcount| to be min(|maxarg|, |n|).",
        "Remove from |S| all entries whose type list is not of length |argcount|.",
        "If |S| is empty, then throw a {{TypeError}}.",
        "Initialize |d| to −1.",
        "Initialize |method| to undefined.",
        "If there is more than one entry in |S|, then set |d| to be the distinguishing argument index "
        "for the entries of |S|.",
        "Initialize |values| to be an empty list, where each entry will be either an IDL value or "
        "the special value “missing”.",
        "Initialize |i| to 0.",
        *guards[:2],
        "Let |callable| be the operation or extended attribute of the single entry in |S|.",
        guards[2],
        "While |i| < |argcount|:",
        "  Let |V| be |args|[|i|].",
        "  Let |type| be the type at index |i| in the type list of the remaining entry in |S|.",
        "  Let |optionality| be the value at index |i| in the list of optionality values of the remaining entry in |S|.",
        "  If |optionality| is “optional” and |V| is undefined, then:",
        "    If the argument at index |i| is declared with a default value, then append to |values| that default value.",
        "    Otherwise, append to |values| the special value “missing”.",
        "  Otherwise, append to |values| the result of converting |V| to IDL type |type|.",
        "  Set |i| to |i| + 1.",
        "While |i| is less than the number of arguments |callable| is declared to take:",
        "  If |callable|'s argument at index |i| is declared with a default value, then append to |values| "
        "that default value.",
        "  Otherwise, if |callable|'s argument at index |i| is not variadic, then append to |values| "
        "the special value “missing”.",
        "  Set |i| to |i| + 1.",
        "Return the pair <|callable|, |values|>."
    ], "overload resolution")
    size, decl = region(text, '<h4 oldids="dom-unsignedlong" id="idl-unsigned-long"', "{{unsigned long}} constant")
    require(plain(decl), "unsigned long The {{unsigned long}} type corresponds to [=/32-bit unsigned integers=].",
            "size type")
    return {"size": size, "unsignedBits": 32, "effective": effective, "resolution": resolution,
            "arity": ["all trailing optional prefixes", "clip to maximum", "TypeError if no entry"],
            "convert": ["left to right", "optional undefined is missing", "omit trailing optional"]}


def extract(inputs):
    return capture(inputs, PINS, {"url": url, "infra": infra, "webidl": webidl})
