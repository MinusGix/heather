"""Iterator Records, their results, synchronous closing and collection."""
COMPLETION = "sec-completion-ao"
DIRECT = "sec-getiteratordirect"
FROM = "sec-getiteratorfrommethod"
NEXT = "sec-iteratornext"
COMPLETE = "sec-iteratorcomplete"
VALUE = "sec-iteratorvalue"
STEP = "sec-iteratorstep"
STEP_VALUE = "sec-iteratorstepvalue"
CLOSE = "sec-iteratorclose"
CLOSE_ALL = "sec-iteratorcloseall"
RESULT = "sec-createiterresultobject"
TO_LIST = "sec-iteratortolist"
HEADERS = {
    COMPLETION: "Completion ( _completionRecord_: a Completion Record, ): a Completion Record",
    DIRECT: ("GetIteratorDirect ( _obj_: an Object, ): either a normal completion containing an Iterator "
             "Record or a throw completion"),
    FROM: ("GetIteratorFromMethod ( _obj_: an ECMAScript language value, _method_: a function object, ): "
           "either a normal completion containing an Iterator Record or a throw completion"),
    NEXT: ("IteratorNext ( _iteratorRecord_: an Iterator Record, optional _value_: an ECMAScript "
           "language value, ): either a normal completion containing an Object or a throw completion"),
    COMPLETE: ("IteratorComplete ( _iteratorResult_: an Object, ): either a normal completion containing "
               "a Boolean or a throw completion"),
    VALUE: ("IteratorValue ( _iteratorResult_: an Object, ): either a normal completion containing an "
            "ECMAScript language value or a throw completion"),
    STEP: ("IteratorStep ( _iteratorRecord_: an Iterator Record, ): either a normal completion "
           "containing either an Object or ~done~, or a throw completion"),
    STEP_VALUE: ("IteratorStepValue ( _iteratorRecord_: an Iterator Record, ): either a normal "
                 "completion containing either an ECMAScript language value or ~done~, or a throw "
                 "completion"),
    CLOSE: ("IteratorClose ( _iteratorRecord_: an Iterator Record, _completion_: a Completion Record, ): "
            "a Completion Record"),
    CLOSE_ALL: ("IteratorCloseAll ( _iters_: a List of Iterator Records, _completion_: a Completion "
                "Record, ): a Completion Record"),
    RESULT: ("CreateIteratorResultObject ( _value_: an ECMAScript language value, _done_: a Boolean, ): "
             "an Object that conforms to the IteratorResult interface"),
    TO_LIST: ("IteratorToList ( _iteratorRecord_: an Iterator Record, ): either a normal completion "
              "containing a List of ECMAScript language values or a throw completion"),
}
