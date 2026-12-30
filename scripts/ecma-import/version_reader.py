"""Follow an event dictionary from Web IDL through DOM to IndexedDB."""
import re

from idl_reader import ordered
from web_source import PINS as WEB, capture, plain
from web_steps import algorithm, read, region, require


PINS = {
    "webidl": WEB["webidl"],
    "dom": ("whatwg/dom", "b86566b9cb3a6bd21feaf0ebc9e8c61a78f68111", "dom.bs",
                  "127067654c309425812725476232d14aeb7686304aacd13210fd6f5708a584bb"),
    "indexeddb": ("w3c/IndexedDB", "f9f83f196f8501429282ff1747ebcbe35d41381a", "index.bs",
                  "98ca68a462e3ae8b0eab7355e8286cfbf56ed55598adf33619caf5e29b270547"),
}


def web_facts(source):
    result = {}
    for name in ("js-to-dictionary", "js-to-boolean", "js-to-nullable", "nullable-to-js"):
        lines, body = region(source, f'<div id="{name}" algorithm=', '</div>')
        _, steps = body.split('\n    1.  ', 1)
        result[name] = {"lines": lines, "steps": ordered("    1.  " + steps)}
    return result


def members(text):
    result = []
    for line in text.strip().splitlines():
        row = re.fullmatch(r"([a-z ]+\??) ([a-zA-Z]+) = (false|null|[0-9]+);", line.strip())
        if not row:
            raise ValueError(f"unsupported dictionary member: {line}")
        result.append(dict(zip(("type", "name", "default"), row.groups(), strict=True)))
    return result


def dom_facts(source):
    span, event = region(source, "\ninterface Event {", "\n};")
    flags = re.findall(r"^  readonly attribute boolean (\w+);", event, re.M)
    lines, block = region(source, "dictionary EventInit {", "\n};")
    dictionary = members(block.split("\n", 1)[1])
    scope, applies = region(source, '<p>When a <dfn export for=Event id=concept-event-constructor>', '<ol>')
    extension, rule_scope = region(source, '<a lt="Other applicable specifications">Specifications</a> may define\n'
                                   '<dfn export id=concept-event-constructor-ext>', '\n\n')
    construct, call = algorithm(source, 'id=concept-event-constructor>constructor</dfn>', "</div>")
    inner, assign = algorithm(source, "<dfn noexport>inner event creation steps</dfn>", "</div>")
    pair, rule = region(source, '<dfn attribute for=Event><code>bubbles</code></dfn>', "\n\n")
    return {"event": {"lines": span, "booleans": flags, "getterLines": pair, "getters": plain(rule)},
            "EventInit": {"lines": lines, "members": dictionary},
            "scope": {"lines": scope, "text": plain(applies)},
            "extensions": {"lines": extension, "text": plain(rule_scope)},
            "construct": {"lines": construct, "steps": call}, "initialize": {"lines": inner, "steps": assign}}


def db_facts(source):
    lines, event = region(source, "interface IDBVersionChangeEvent :", "</xmp>")
    interface, dictionary = event.split("};\n\n", 1)
    intro, ctor, *attrs = interface.splitlines()
    require(intro, "interface IDBVersionChangeEvent : Event {", "event parent")
    require(ctor.strip(), "constructor(DOMString type, optional IDBVersionChangeEventInit eventInitDict = {});",
            "version event constructor")
    declarations = []
    for line in attrs:
        row = re.fullmatch(r"  readonly attribute ([a-z ]+\??) ([a-zA-Z]+);", line)
        if not row:
            raise ValueError(f"unexpected version attribute: {line}")
        declarations.append({"type": row[1], "name": row[2]})
    heading, body = dictionary.strip().split("\n", 1)
    require(heading, "dictionary IDBVersionChangeEventInit : EventInit {", "event dictionary parent")
    require(body[-3:], "\n};", "dictionary ending")
    getters = {}
    for item in declarations:
        name = item["name"]
        tag = f"<dfn attribute for=IDBVersionChangeEvent>{name}</dfn>"
        span, rule = region(source, tag, " It represents")
        require(plain(rule), name + " getter steps are to return the value it was initialized to.",
                name + " readback")
        getters[name] = {"lines": span, "returns": name}
    link = "Events are constructed as defined in [[DOM#constructing-events]]."
    require(source.count(link), 1, "event construction rule")
    # An event interface can add constructing steps after the DOM copy.
    # Refuse this projection if IndexedDB starts using that extension point.
    if re.search(r"event constructing steps|concept-event-constructor-ext", source, re.I):
        raise ValueError("review IndexedDB event constructing steps")
    firing, steps = region(source, "<dfn>fire a version change event</dfn>", "NOTE:")
    first = steps.split("\n  1. ")
    require(len(first), 9, "version change event firing steps")
    require(plain(first[3]), "Set |event|'s {{Event/bubbles}} and {{Event/cancelable}} attributes to false.",
            "fired event flags")
    return {"fire": {"lines": firing, "step": 3, "bubbles": False, "cancelable": False},
            "lines": lines, "attributes": declarations, "members": members(body[:-3]), "getters": getters,
            "constructingSteps": [],
            "constructor": "DOM#constructing-events", "constructorLine": source.count("\n", 0, source.index(link)) + 1}


def extract(inputs):
    return capture(inputs, PINS, {"webidl": web_facts, "dom": dom_facts, "indexeddb": db_facts})


def conversions(webidl, dom):
    # All branches, including those that cannot match this dictionary.
    # The selected members are optional with defaults and none is a callback.
    read(webidl["js-to-dictionary"]["steps"], {
        "1": "If |jsDict| [=is not an Object=] and |jsDict| is neither undefined nor null, then "
             "[=JavaScript/throw=] a {{TypeError}}.",
        "2": "Let |idlDict| be an empty [=ordered map=], representing a dictionary of type |D|.",
        "3": "Let |dictionaries| be a list consisting of |D| and all of |D|'s [=inherited dictionaries=], "
             "in order from least to most derived.",
        "4": "For each dictionary |dictionary| in |dictionaries|, in order:",
        "4.1": "For each dictionary member |member| declared on |dictionary|, in lexicographical order:",
        "4.1.1": "Let |key| be the [=identifier=] of |member|.",
        "4.1.2": "If |jsDict| is either undefined or null, then:",
        "4.1.2.1": "Let |jsMemberValue| be undefined.",
        "4.1.3": "Otherwise,",
        "4.1.3.1": "Let |jsMemberValue| be [=?=] Get(|jsDict|, |key|).",
        "4.1.4": "If |jsMemberValue| is not undefined, then:",
        "4.1.4.1": "Let |idlMemberValue| be the result of [=converted to an IDL value|converting=] "
                   "|jsMemberValue| to an IDL value whose type is the type |member| is declared to be of.",
        "4.1.4.2": "[=map/Set=] |idlDict|[|key|] to |idlMemberValue|.",
        "4.1.5": "Otherwise, if |jsMemberValue| is undefined but |member| has a [=dictionary "
                 "member/default value=], then:",
        "4.1.5.1": "Let |idlMemberValue| be |member|'s default value.",
        "4.1.5.2": "[=map/Set=] |idlDict|[|key|] to |idlMemberValue|.",
        "4.1.6": "Otherwise, if |jsMemberValue| is undefined and |member| is [=dictionary "
                 "member/required=], then throw a {{TypeError}}.",
        "5": "Return |idlDict|.",
    })
    read(webidl["js-to-boolean"]["steps"], {
        "1": "Let |x| be the result of computing ToBoolean(|V|).",
        "2": "Return the IDL {{boolean}} value that is the one that represents the same truth value as the "
             "JavaScript Boolean value |x|.",
    })
    read(webidl["js-to-nullable"]["steps"], {
        "1": "If |V| [=is not an Object=], and the conversion to an IDL value is being performed due to "
             "|V| being assigned to an [=attribute=] whose type is a [=nullable type|nullable=] [=callback "
             "function=] that is annotated with [{{LegacyTreatNonObjectAsNull}}], then return the IDL "
             "[=nullable type=] |T|? value null.",
        "2": "Otherwise, if |V| is undefined, and |T| [=includes undefined=], return the unique "
             "{{undefined}} value.",
        "3": "Otherwise, if |V| is null or undefined, then return the IDL [=nullable type=] |T|? value null.",
        "4": "Otherwise, return the result of [=converted to an IDL value|converting=] |V| using the rules "
             "for the [=nullable types/inner type|inner IDL type=] T.",
    })
    read(webidl["nullable-to-js"]["steps"], {
        "1": "If the IDL [=nullable type=] |T|? value is null, then the JavaScript value is null.",
        "2": "Otherwise, the JavaScript value is the result of [=converted to a JavaScript "
             "value|converting=] the IDL [=nullable type=] value to the [=nullable types/inner type|inner "
             "IDL type=] |T|.",
    })
    require(dom["scope"]["text"], "When a constructor of the {{Event}} interface, or of an interface that "
            "inherits from the {{Event}} interface, is invoked, these steps must be run, given the arguments "
            "type and eventInitDict:", "event constructor scope")
    require(dom["extensions"]["text"], "Specifications may define event constructing steps for all or some "
            "events. The algorithm is passed event (an event) and eventInitDict (an {{EventInit}}) as indicated "
            "in the inner event creation steps.", "event extension point")
    read(dom["construct"]["steps"], {
        "1": "Let event be the result of running the inner event creation steps with this interface, null, "
             "now, and eventInitDict.",
        "2": "Initialize event's {{Event/type}} attribute to type.",
        "3": "Return event.",
    })
    read(dom["initialize"]["steps"], {
        "1": "Let event be the result of creating a new object using eventInterface. If realm is non-null, "
             "then use that realm; otherwise, use the default behavior defined in Web IDL. As of the time "
             "of this writing Web IDL does not yet define any default behavior; see whatwg/webidl#135.",
        "2": "Set event's initialized flag.",
        "3": "Initialize event's {{Event/timeStamp}} attribute to the relative high resolution coarse time "
             "given time and event's relevant global object.",
        "4": "For each member → value of dictionary: if event has an attribute whose identifier is member, "
             "then initialize that attribute to value.",
        "5": "Run the event constructing steps with event and dictionary.",
        "6": "Return event.",
    })


def layout(facts):
    """Implement js-to-dictionary 3–4.1 on a checked inheritance chain."""
    dom, db = facts["dom"], facts["indexeddb"]
    conversions(facts["webidl"], dom)
    require(dom["event"]["getters"], "bubbles and cancelable attributes must return the values they were "
            "initialized to.", "inherited event getters")
    require(db["fire"]["step"], 3, "fired event step")
    if db["fire"]["bubbles"] is not False or db["fire"]["cancelable"] is not False:
        raise ValueError("unexpected fired event initializer")
    base = dom["EventInit"]["members"]
    derived = db["members"]
    require(db["constructingSteps"], [], "additional event constructing steps")
    require(db["constructor"], "DOM#constructing-events", "event construction")
    for m in base:
        if m["name"] not in dom["event"]["booleans"]:
            raise ValueError(f"missing boolean event attribute: {m['name']}")
        require((m["type"], m["default"]), ("boolean", "false"), "event flag")
    names = [m["name"] for m in base + derived]
    # Later stages use these names for their own observations.
    require(sorted(names), ["bubbles", "cancelable", "composed", "newVersion", "oldVersion"], "version fields")
    require({m["name"] for m in base}, {"bubbles", "cancelable", "composed"}, "event flags")
    attrs = {a["name"]: a["type"] for a in db["attributes"]}
    require(len(db["attributes"]), len(derived), "attribute count")
    require(set(db["getters"]), set(attrs), "event getters")
    for m in derived:
        name = m["name"]
        require(attrs.get(name), m["type"], "dictionary and attribute types")
        require(db["getters"][name]["returns"], name, "getter result")
        require((m["type"], m["default"]), ("unsigned long long?", "null") if name == "newVersion"
                else ("unsigned long long", "0"), "version type and default")
    return [m for dictionary in (base, derived) for m in sorted(dictionary, key=lambda m: m["name"])]
