"""Check the six attributes behind the Heather descriptor representation."""
from dataclasses import dataclass
import re

TABLE = "table-object-property-attributes"
FIELDS = ("Value", "Writable", "Get", "Set", "Enumerable", "Configurable")


def vocabulary(lines):
    names = {k: k for k in FIELDS}
    if any("[[Getter]]" in line or "[[Setter]]" in line for line in lines):
        names.update(Get="Getter", Set="Setter")
    return names


def classification(text):
    paragraphs = re.findall(r"^ *<p>Property Descriptor values may be further classified .*?</p>", text, re.M)
    if len(paragraphs) != 1:
        raise ValueError("expected the definition of the three Property Descriptor classes")
    return paragraphs[0]


@dataclass(frozen=True)
class Attributes:
    getter: str
    setter: str
    writable: str
    enumerable: str
    configurable: str

    @property
    def defaults(self):
        return "Undefined", self.writable, "None", "None", self.enumerable, self.configurable


def read(paragraph, table):
    names = vocabulary([table])
    get, put = names["Get"], names["Set"]
    expected = (
        "<p>Property Descriptor values may be further classified as data Property Descriptors and accessor "
        "Property Descriptors based upon the existence or use of certain fields. A data Property Descriptor "
        "is one that includes any fields named either [[Value]] or [[Writable]]. An accessor Property Descriptor "
        f"is one that includes any fields named either [[{get}]] or [[{put}]]. Any Property Descriptor may have "
        "fields named [[Enumerable]] and [[Configurable]]. A Property Descriptor value may not be both a data "
        "Property Descriptor and an accessor Property Descriptor; however, it may be neither (in which case it "
        "is a generic Property Descriptor). A <dfn>fully populated Property Descriptor</dfn> is one that is either "
        "an accessor Property Descriptor or a data Property Descriptor and that has all of the corresponding "
        'fields defined in <emu-xref href="#table-object-property-attributes"></emu-xref>.</p>'
    )
    if " ".join(paragraph.split()) != expected:
        raise ValueError("review descriptor field sets and fully populated records")

    head, *rows = re.findall(r"<tr>(.*?)</tr>", table, re.S)
    if re.findall(r"<th>(.*?)</th>", head) != [
        "Attribute Name", "Types of property for which it is present", "Value Domain", "Default Value", "Description",
    ]:
        raise ValueError("review property attribute columns")
    boolean = {}
    for key, row in zip(FIELDS, rows, strict=True):
        name, kind, domain, default, desc = [" ".join(c.split()) for c in re.findall(r"<td>(.*?)</td>", row, re.S)]
        expected_kind = ("data property" if key in ("Value", "Writable") else
                         "accessor property" if key in ("Get", "Set") else "data property or accessor property")
        if name != f"[[{names[key]}]]" or kind != expected_kind:
            raise ValueError(f"review property attribute {name}")
        if key in ("Get", "Set"):
            # Earlier editions put the callability requirement in the description.
            if not (domain == "a function object or *undefined*" or
                    (domain == "an Object or *undefined*" and
                     desc.startswith("If the value is an Object it must be a function object."))):
                raise ValueError(f"review callability of {name}")
        elif key == "Value":
            if domain != "an ECMAScript language value":
                raise ValueError("review property value type")
        else:
            if domain != "a Boolean" or default not in ("*true*", "*false*"):
                raise ValueError(f"expected a Boolean attribute {name}")
            boolean[key] = default[1:-1]
            continue
        if default != "*undefined*":
            raise ValueError(f"expected undefined default for {name}")
    return Attributes(get, put, boolean["Writable"], boolean["Enumerable"], boolean["Configurable"])
