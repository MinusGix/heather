"""Completion records and syntax-directed statement evaluation."""
UPDATE = "sec-updateempty"
REFERENCE = "sec-identifiers-runtime-semantics-evaluation"
LEXICAL = "sec-let-and-const-declarations-runtime-semantics-evaluation"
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
        NONEMPTY: "block",
        "StatementList : StatementList StatementListItem": "sequence",
    },
    EMPTY: {"EmptyStatement : `;`": "empty_statement"},
    REFERENCE: {
        "IdentifierReference : Identifier": "reference_name",
        "IdentifierReference : `yield`": "reference_yield",
        "IdentifierReference : `await`": "reference_await",
    },
    LEXICAL: {
        "LexicalDeclaration : LetOrConst BindingList `;`": "lexical_declaration",
        "BindingList : BindingList `,` LexicalBinding": "comma_binding",
        "LexicalBinding : BindingIdentifier": "bare_binding",
        "LexicalBinding : BindingIdentifier Initializer": "value_binding",
        "LexicalBinding : BindingPattern Initializer": "pattern_binding",
    },
    TRY: {
        "TryStatement : `try` Block Catch": "try_catch",
        "TryStatement : `try` Block Finally": "try_finally",
        "TryStatement : `try` Block Catch Finally": "try_catch_finally",
    },
}
SYNTAX = dict.fromkeys(PRODUCTIONS, "Runtime Semantics: Evaluation")
HEADERS = {**OPERATIONS, **SYNTAX}
