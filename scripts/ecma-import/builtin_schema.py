"""Signatures and slot requirements for built-ins and argument accessors."""
import hashlib
import re

NORMAL = "sec-normalcompletion"
CREATE = "sec-createbuiltinfunction"
GET = "sec-makearggetter"
SET = "sec-makeargsetter"
BEHAVIOUR = ("an Abstract Closure, a set of algorithm steps, or some other definition of a function's behaviour "
             "provided in this specification")
HEADERS = {
    NORMAL: "NormalCompletion ( _value_: any value except a Completion Record, ): a normal completion",
    CREATE: (f"CreateBuiltinFunction ( _behaviour_: {BEHAVIOUR}, _length_: a non-negative integer or +&infin;, "
             "_name_: a property key or a Private Name, _additionalInternalSlotsList_: a List of names of internal slots, "
             "optional _realm_: a Realm Record, optional _prototype_: an Object or *null*, optional _prefix_: a String, "
             "optional _async_: a Boolean, ): a built-in function object"),
    GET: "MakeArgGetter ( _name_: a String, _env_: an Environment Record, ): a function object",
    SET: "MakeArgSetter ( _name_: a String, _env_: an Environment Record, ): a function object",
}


def requirements(text, *, earlier=False):
    """The slot list in CreateBuiltinFunction is given by reference.

    Review all three sources of required slots. The draft renames P and O
    in the inheritance example. ES2025 lacks the Async slot.
    """
    def unique(pattern, *digests):
        matches = re.findall(pattern, text)
        if len(matches) != 1 or hashlib.sha256(matches[0].encode()).hexdigest() not in digests:
            raise ValueError("review the built-in slot requirements")
        return matches[0]

    ordinary = unique(r"(?m)^    <p>All ordinary objects have an internal slot called .*?</p>\n"
                      r"    <p>Every ordinary object has a Boolean-valued .*?</p>",
                      "6add4f72ebcf96e2da6163c32190fbc91eeb4c4454e041fe40386dbef93bd638",
                      "dd0fcd45aba9add77cf632c3b1136c5648c22ae95e37e915b54c76670a7d601c")
    private = unique(r"(?m)^        <p>All objects have an internal slot named .*?</p>",
                     "4a298864dbbf8abfd95210945d3b97e9765f8a532641f9ecdc02e08f27c460e1")
    slots = unique(r"(?ms)^    <p>A built-in function object is an ordinary object; .*?^    </ul>\n"
                   r"    <p>The initial value .*?\n    <p>A built-in .*?\n    <p>A built-in .*?</p>",
                   "538138a706af262a587fff4acfb04a6d0c97dfdd77d4257568cbfa2dc77780aa" if earlier else
                   "b9db7dc338b6dd9f68b29416b2e7ab690b9b09e05fc66f50806595c246373891")
    return ordinary, private, slots
