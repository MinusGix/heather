"""Completion records and the evaluation of try statements."""
UPDATE = "sec-updateempty"
TRY = "sec-try-statement-runtime-semantics-evaluation"
OPERATIONS = {
    UPDATE: ("UpdateEmpty ( _completionRecord_: a Completion Record, "
             "_value_: any value except a Completion Record, ): a Completion Record"),
}
PRODUCTIONS = {
    TRY: {
        "TryStatement : `try` Block Catch": "try_catch",
        "TryStatement : `try` Block Finally": "try_finally",
        "TryStatement : `try` Block Catch Finally": "try_catch_finally",
    },
}
SYNTAX = {TRY: "Runtime Semantics: Evaluation"}
HEADERS = {**OPERATIONS, **SYNTAX}
