"""Follow the delayed receiver default and the internal method's argument list."""
from dataclasses import dataclass

from references import Reader
from source import PARAMETER, REFLECT_DELETE, REFLECT_GET, REFLECT_HAS, REFLECT_SET
from structured import require


@dataclass(frozen=True)
class Plan:
    method: str
    failure: str
    default: str | None
    arguments: tuple[str, ...]


METHODS = {
    REFLECT_DELETE: ("[[Delete]]", "delete_property", ()),
    REFLECT_HAS: ("[[HasProperty]]", "has", ()),
    REFLECT_GET: ("[[Get]]", "get", (("_receiver_", "receiver"),)),
    REFLECT_SET: ("[[Set]]", "set", (("_V_", "value"), ("_receiver_", "receiver"))),
}


def read(rule):
    source, method, arguments = METHODS[rule.clause]
    reader = Reader(rule)
    target = reader.names["_target_"]
    raw = reader.names["_propertyKey_"]
    failure, = reader.match(rf"If {target} is not an Object, throw a \*(TypeError|RangeError)\* exception\.")
    key = reader.bind(f"? ToPropertyKey({raw})")
    default = None
    if arguments:
        receiver = reader.names["_receiver_"]
        reader.expect(f"If {receiver} is not present, then")
        variable, = reader.match(rf"Set {receiver} to ({PARAMETER.pattern})\.", 1)
        values = {target: "target", raw: "input"}
        if rule.clause == REFLECT_SET:
            values[reader.names["_V_"]] = "value"
        require(variable in values, "expected an available receiver default")
        default = values[variable]
    reader.method(target, source, [key, *(reader.names[name] for name, _ in arguments)], 0)
    reader.finish()
    return Plan(method, failure, default, tuple(label for _, label in arguments))
