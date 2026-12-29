"""Check the upstream sources behind Document.all and the browser private-element hook.

The input languages here are HTML source, Bikeshed and ecmarkup. Keep
only the selected facts and provenance in the offline input. Pins cover
the entire files, including the prose outside these narrow readers.
"""
import hashlib
from html import unescape
import json
import re

from source import DIRECTORY, REVISION, SPEC_SHA256


PINS = {
    "html": ("whatwg/html", "dfb63a41172a0a91253f9165cf6db69cd6a396ca", "source",
             "127c1fc3b2b77fb15bfc4ff06a024a22015e9cc9d5f2960d301154d78d2d4054"),
    "webidl": ("whatwg/webidl", "fac975b6f6c86c94723696d68ab12e367d42091b", "index.bs",
               "8674b86b9f0e04b8c374f9cba9cc7f109b1580aa82ef9cab6fbb634778ecb812"),
    "ecma": ("tc39/ecma262", REVISION, "spec.html", SPEC_SHA256),
}
SNAPSHOT = DIRECTORY / "web.json"


def one(pattern, text, label):
    matches = list(re.finditer(pattern, text))
    if len(matches) != 1:
        raise ValueError(f"{label}: expected one match, got {len(matches)}")
    return matches[0]


def contains(source, *phrases):
    for phrase in phrases:
        if phrase not in source:
            raise ValueError(f"missing {phrase!r}")


def plain(text):
    return " ".join(unescape(re.sub(r"<[^>]*>", "", text)).split())


def fragment(text, start, end):
    if text.count(start) != 1:
        raise ValueError(f"expected exactly one {start}")
    first = text.index(start)
    return plain(text[first:text.index(end, first)])


def private_host(text):
    step = fragment(text, '<h5 id="the-hostensurecanaddprivateelement-implementation">', '</ol>')
    prefix = ("HostEnsureCanAddPrivateElement(O) JavaScript contains an implementation-defined "
              "HostEnsureCanAddPrivateElement(O) abstract operation. User agents must use the following "
              "implementation: JAVASCRIPT ")
    rule = re.fullmatch(re.escape(prefix) + r"If O is a (\w+) object, or implements (\w+), then return "
                        r"ThrowCompletion\(a new (\w+)\)\. Return NormalCompletion\(unused\)\.", step)
    if not rule:
        raise ValueError("unexpected HTML implementation of HostEnsureCanAddPrivateElement")
    return {"object": rule[1], "implements": rule[2], "throw": rule[3]}


def html_facts(text):
    source = fragment(text, 'partial interface <span id="Document-partial">', "};</code></pre>")
    declaration = one(r"\[([\w, ]+)\] (readonly )?attribute (\w+) all;", source, "dom-document-all")
    extensions = declaration[1].split(", ")
    collection = declaration[3]
    getter = fragment(text, '<dfn attribute for="Document"><code data-x="dom-document-all">', "</p>")
    contains(getter, f"all attribute must return an {collection} rooted at the Document node")
    # Use the normative paragraph. The adjacent note describing the result
    # of ToBoolean is not the source of the JavaScript semantics.
    contract = fragment(text, f'<p w-nodev>Objects that implement the <code>{collection}</code>', "</p>")
    call = one(r"an additional \[\[(\w+)\]\] internal method", contract, "callable interface")
    slot = one(r"also have an \[\[(\w+)\]\] internal slot", contract, "host-defined slot")
    contains(text, f'data-x-href="https://tc39.es/ecma262/#sec-{slot[1]}-internal-slot"')
    dom = fragment(text, '[<span>LegacyOverrideBuiltIns</span>]\npartial interface <dfn id="document"', "};</code></pre>")
    contains(dom, "[LegacyOverrideBuiltIns] partial interface Document", "getter object (DOMString name);")
    if "setter " in dom + source:
        raise ValueError("unexpected Document setter")
    named = fragment(text, '<p id="dom-document-nameditem">', "</ol>")
    contains(named, "Otherwise, if elements has only one element, return that element.")
    images = fragment(text, '<dfn data-x="dom-document-nameditem-filter">', "</ul>")
    contains(images, "img, or object element whose name content attribute's value is name")
    return {
        "interface": "Document", "attribute": "all", "type": collection,
        "extensions": extensions, "readonly": bool(declaration[2]),
        "method": call[1], "slot": slot[1], "overrideBuiltIns": True, "namedSetter": False,
        "singleNamedImage": "element", "HostEnsureCanAddPrivateElement": private_host(text),
    }


def flag(value):
    if value not in ("false", "true"):
        raise ValueError(f"expected a Boolean, got {value!r}")
    return value == "true"


def idl_facts(text):
    same = fragment(text, '<h4 id="SameObject"', '<div class="example"')
    contains(same, "the same value must always be returned.")
    create = fragment(text, 'id="dfn-attribute-setter"', "Assert: |attribute|'s type")
    excluded = one(r"If \|attribute\| is \[=read only=\] and does not have a (.+?) \[=extended attribute=\], "
                   r"return undefined", create, "readonly setter")
    exceptions = re.findall(r"\[\{\{(\w+)\}\}\]", excluded[1])
    shared = fragment(text, '<h4 id="js-attributes"', "To <dfn>define the static attributes")
    contains(shared, "[=Regular attributes=] are exposed on the [=interface prototype object=]")
    attrs = fragment(text, "To <dfn>define the attributes</dfn>", "</div>")
    configurable = one(r"Let \|configurable\| be false if \|attr\| is \[=unforgeable=\] and (\w+) otherwise",
                       attrs, "regular attribute")
    descriptor = one(r"PropertyDescriptor\{\\\[\[Getter\]\]: \|getter\|, \\\[\[Setter\]\]: \|setter\|, "
                     r"\\\[\[Enumerable\]\]: (\w+), \\\[\[Configurable\]\]: \|configurable\|\}", attrs, "accessor")
    override = fragment(text, '<h4 id="LegacyOverrideBuiltIns"', '<div class="example"')
    contains(override, "specified on a [=partial interface=] definition, it is considered to appear on the [=interface=] itself.")
    visible = fragment(text, 'id="dfn-named-property-visibility"', "Let |prototype|")
    decision = one(r"If \|P\| is not a .*? then return (\w+)\. 1\. If \|O\| has an own property named \|P\|, "
                   r"then return (\w+)\..*?LegacyOverrideBuiltIns.*?then return (\w+)\.", visible, "visibility")

    get = fragment(text, '<h4 id="legacy-platform-object-getownproperty"', "</div>")
    set_ = fragment(text, '<h4 id="legacy-platform-object-set"', "</div>")
    lookup = r"LegacyPlatformObjectGetOwnProperty\(\|O\|, \|P\|, (\w+)\)\."
    read = one(r"Return \[=\?=\] " + lookup, get, "[[GetOwnProperty]]")
    write = one(r"Let \|ownDesc\| be \[=\?=\] " + lookup, set_, "[[Set]]")
    last = one(r"(Perform|Return) \[=\?=\] OrdinarySetWithOwnDescriptor"
               r"\(\|O\|, \|P\|, \|V\|, \|Receiver\|, \|ownDesc\|\)\.$", set_, "set fallback")
    own = fragment(text, 'id="LegacyPlatformObjectGetOwnProperty"', "</div>")
    _, branch = own.split("and |ignoreNamedProps| is false, then:")
    contains(branch, "[=named property visibility algorithm=]", "[=determine the value of a named property=]",
             "Return OrdinaryGetOwnProperty(|O|, |P|).")
    writable = one(r"\\\[\[Writable\]\] to true, otherwise set it to (\w+)\.", branch, "named writability")
    enumerable = one(r"\\\[\[Enumerable\]\] to false, otherwise set it to (\w+)\.", branch, "named enumerability")
    config = one(r"\\\[\[Configurable\]\] to (\w+)\.", branch, "named configurability")
    return {
        "SameObject": "stable identity per receiver", "setterExceptions": exceptions,
        "regular": {"enumerable": flag(descriptor[1]), "configurable": flag(configurable[1])},
        "visible": dict(zip(("unsupported", "own", "override"), map(flag, decision.groups()), strict=True)),
        "named": {"writable": flag(writable[1]), "enumerable": flag(enumerable[1]), "configurable": flag(config[1])},
        "ignoreNamedOnRead": flag(read[1]), "ignoreNamedOnWrite": flag(write[1]),
        "OrdinarySetWithOwnDescriptor": last[1],
    }


def ecma_facts(text):
    legacy = fragment(text, '<emu-annex id="sec-IsHTMLDDA-internal-slot">', "</emu-note>")
    contains(legacy, "document.all object", "host-defined exotic object with this slot")
    method = fragment(text, '<h2>[[Set]] ( _P_, _V_, _Receiver_ )</h2>', "</ul>")
    result = one(r"The normal return type is (\w+)\.", method, "[[Set]] invariant")
    hook = fragment(text, '<emu-clause id="sec-hostensurecanaddprivateelement"', "</emu-clause>")
    contains(hook, "If _O_ is not a host-defined exotic object, this abstract operation must return "
             "NormalCompletion(~unused~) and perform no other steps.",
             "Any two calls of this abstract operation with the same argument must return the same kind "
             "of Completion Record.",
             "The default implementation of HostEnsureCanAddPrivateElement is to return NormalCompletion(~unused~).",
             "This abstract operation is only invoked by ECMAScript hosts that are web browsers.")
    return {"setReturn": result[1], "privateHost": {"default": "unused", "stable": True, "onlyBrowser": True}}


def capture(inputs, pins, readers):
    facts = {}
    for name, (repo, revision, file, digest) in pins.items():
        raw = inputs[name]
        if hashlib.sha256(raw).hexdigest() != digest:
            raise ValueError(f"expected unmodified {repo}@{revision}/{file}")
        read = readers[name]
        facts[name] = {"source": f"https://github.com/{repo}/blob/{revision}/{file}", "sha256": digest,
                       "facts": read(raw.decode("utf-8"))}
    return json.dumps(facts, ensure_ascii=False, indent=2) + "\n"


def extract(inputs):
    return capture(inputs, PINS, {"html": html_facts, "webidl": idl_facts, "ecma": ecma_facts})
