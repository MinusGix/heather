"""Synchronous generator operations reached from list iteration."""
START = "sec-generatorstart"
LIST = "sec-createlistiteratorRecord"
CREATE = "sec-createiteratorfromclosure"
VALIDATE = "sec-generatorvalidate"
KIND = "sec-getgeneratorkind"
RETURN_COMPLETION = "sec-returncompletion"
THROW_COMPLETION = "sec-throwcompletion"
RESUME = "sec-generatorresume"
ABRUPT = "sec-generatorresumeabrupt"
NEXT = "sec-generator.prototype.next"
RETURN = "sec-generator.prototype.return"
THROW = "sec-generator.prototype.throw"
STRING = "sec-string.prototype-%symbol.iterator%"
YIELD = "sec-generatoryield"
BRANDED = {f"sec-%{kind.lower()}iteratorprototype%.next": kind for kind in ("String", "Map", "Set")}
PROTOTYPE = {
    **{key: f"%{kind}IteratorPrototype%.next ( )" for key, kind in BRANDED.items()},
    NEXT: "%GeneratorPrototype%.next ( _value_ )",
    RETURN: "%GeneratorPrototype%.return ( _value_ )",
    THROW: "%GeneratorPrototype%.throw ( _exception_ )",
}
METHODS = {
    RETURN_COMPLETION: "ReturnCompletion ( _value_: an ECMAScript language value, ): a return completion",
    THROW_COMPLETION: "ThrowCompletion ( _value_: an ECMAScript language value, ): a throw completion",
    RESUME: ("GeneratorResume ( _generator_: an ECMAScript language value, "
             "_value_: an ECMAScript language value or ~empty~, _generatorBrand_: a String or ~empty~, "
             "): either a normal completion containing an ECMAScript language value or a throw completion"),
    ABRUPT: ("GeneratorResumeAbrupt ( _generator_: an ECMAScript language value, "
             "_abruptCompletion_: a return completion or a throw completion, _generatorBrand_: a String or ~empty~, "
             "): either a normal completion containing an ECMAScript language value or a throw completion"),
    **PROTOTYPE,
}
OPERATIONS = {
    **METHODS,
    START: ("GeneratorStart ( _generator_: a Generator, _generatorBody_: "
            "a |FunctionBody| Parse Node or an Abstract Closure with no parameters, ): ~unused~"),
    STRING: "String.prototype [ %Symbol.iterator% ] ( )",
    YIELD: ("GeneratorYield ( _iteratorResult_: an Object that conforms to the IteratorResult interface, "
            "): either a normal completion containing an ECMAScript language value or an abrupt completion"),
    VALIDATE: ("GeneratorValidate ( _generator_: an ECMAScript language value, _generatorBrand_: a String or ~empty~, "
               "): either a normal completion containing one of ~suspended-start~, ~suspended-yield~, or ~completed~, "
               "or a throw completion"),
    KIND: "GetGeneratorKind ( ): ~non-generator~, ~sync~, or ~async~",
    CREATE: ("CreateIteratorFromClosure ( _closure_: an Abstract Closure with no parameters, "
             "_generatorBrand_: a String or ~empty~, _generatorPrototype_: an Object, optional "
             "_extraSlots_: a List of names of internal slots, ): a Generator"),
    LIST: "CreateListIteratorRecord ( _list_: a List of ECMAScript language values, ): an Iterator Record",
}

BODY = "sec-runtime-semantics-evaluategeneratorbody"
PRODUCTION = "GeneratorBody : FunctionBody"
METHOD = "EvaluateGeneratorBody"
BODY_HEADER = (f"Runtime Semantics: {METHOD} ( _functionObject_: an ECMAScript function object, "
               "_argumentsList_: a List of ECMAScript language values, ): a throw completion or a return completion")
HEADERS = {**OPERATIONS, BODY: BODY_HEADER}
