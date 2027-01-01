"""Synchronous generator operations reached from list iteration."""
LIST = "sec-createlistiteratorRecord"
CREATE = "sec-createiteratorfromclosure"
HEADERS = {
    CREATE: ("CreateIteratorFromClosure ( _closure_: an Abstract Closure with no parameters, "
             "_generatorBrand_: a String or ~empty~, _generatorPrototype_: an Object, optional "
             "_extraSlots_: a List of names of internal slots, ): a Generator"),
    LIST: "CreateListIteratorRecord ( _list_: a List of ECMAScript language values, ): an Iterator Record",
}
