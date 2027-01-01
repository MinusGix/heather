"""Completion records and syntax-directed statement evaluation."""
UPDATE = "sec-updateempty"
TRY = "sec-try-statement-runtime-semantics-evaluation"
BLOCK = "sec-block-runtime-semantics-evaluation"
EMPTY = "sec-empty-statement-runtime-semantics-evaluation"
NONEMPTY = "Block : `{` StatementList `}`"
OPERATIONS = {
    UPDATE: ("UpdateEmpty ( _completionRecord_: a Completion Record, "
             "_value_: any value except a Completion Record, ): a Completion Record"),
}
PRODUCTIONS = {
    BLOCK: {
        "Block : `{` `}`": "empty_block",
        NONEMPTY: None,  # Declaration instantiation and lexical environment restoration.
        "StatementList : StatementList StatementListItem": "sequence",
    },
    EMPTY: {"EmptyStatement : `;`": "empty_statement"},
    TRY: {
        "TryStatement : `try` Block Catch": "try_catch",
        "TryStatement : `try` Block Finally": "try_finally",
        "TryStatement : `try` Block Catch Finally": "try_catch_finally",
    },
}
SYNTAX = dict.fromkeys(PRODUCTIONS, "Runtime Semantics: Evaluation")
HEADERS = {**OPERATIONS, **SYNTAX}
