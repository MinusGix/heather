"""The two allocation paths for arguments. Only the mapped path is exotic."""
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
