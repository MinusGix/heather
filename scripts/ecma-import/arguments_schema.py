"""The two creation paths and the five methods installed on a mapped arguments object."""
PLAIN = "sec-createunmappedargumentsobject"
MAPPED = "sec-createmappedargumentsobject"
HEADERS = {
    PLAIN: ("CreateUnmappedArgumentsObject ( _argumentsList_: a List of ECMAScript language values, "
            "): an ordinary object"),
    MAPPED: ("CreateMappedArgumentsObject ( _func_: an Object, _formals_: a Parse Node, "
             "_argumentsList_: a List of ECMAScript language values, _env_: an Environment Record, "
             "): an arguments exotic object"),
}
METHODS = {
    "GetOwnProperty": "getownproperty-p",
    "DefineOwnProperty": "defineownproperty-p-desc",
    "Get": "get-p-receiver",
    "Set": "set-p-v-receiver",
    "Delete": "delete-p",
}

OWN, DEFINE, READ, WRITE, DELETE = ("sec-arguments-exotic-objects-" + suffix for suffix in METHODS.values())
INTERNAL = {
    OWN: ("[[GetOwnProperty]] ( _P_: a property key, ): a normal completion containing "
          "either a Property Descriptor or *undefined*"),
    DEFINE: ("[[DefineOwnProperty]] ( _P_: a property key, _Desc_: a Property Descriptor, "
             "): a normal completion containing a Boolean"),
    READ: ("[[Get]] ( _P_: a property key, _Receiver_: an ECMAScript language value, "
           "): either a normal completion containing an ECMAScript language value or a throw completion"),
    WRITE: ("[[Set]] ( _P_: a property key, _V_: an ECMAScript language value, _Receiver_: an ECMAScript language value, "
            "): either a normal completion containing a Boolean or a throw completion"),
    DELETE: ("[[Delete]] ( _P_: a property key, ): either a normal completion containing a Boolean or a throw completion"),
}
