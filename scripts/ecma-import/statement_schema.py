"""Completion records and syntax-directed statement evaluation."""
UPDATE = "sec-updateempty"
REFERENCE = "sec-identifiers-runtime-semantics-evaluation"
LEXICAL = "sec-let-and-const-declarations-runtime-semantics-evaluation"
TRY = "sec-try-statement-runtime-semantics-evaluation"
BLOCK = "sec-block-runtime-semantics-evaluation"
EMPTY = "sec-empty-statement-runtime-semantics-evaluation"
MODULE = "sec-module-semantics-runtime-semantics-evaluation"
EXPORT = "sec-exports-runtime-semantics-evaluation"
BOUND = "sec-initializeboundname"
DECLARATIONS = (REFERENCE, LEXICAL, BOUND, EXPORT)
REEXPORT = "`export` ExportFromClause FromClause WithClause? `;`"
NAMED = "`export` NamedExports `;`"
EXPORT_EMPTY = f"ExportDeclaration : {REEXPORT} / {NAMED}"
FORWARD = {"export_variable": "VariableStatement", "export_declaration": "Declaration",
           "export_hoistable": "HoistableDeclaration"}
NONEMPTY = "Block : `{` StatementList `}`"
OPERATIONS = {
    BOUND: ("InitializeBoundName ( _name_: a String, _value_: an ECMAScript language value, "
            "_environment_: an Environment Record or *undefined*, ): "
            "either a normal completion containing ~unused~ or an abrupt completion"),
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
    MODULE: {
        "Module : [empty]": "empty_module",
        "ModuleBody : ModuleItemList": "module_body",
        "ModuleItemList : ModuleItemList ModuleItem": "module_sequence",
        "ModuleItem : ImportDeclaration": "import_declaration",
    },
    EXPORT: {
        EXPORT_EMPTY: "export_names",
        "ExportDeclaration : `export` VariableStatement": "export_variable",
        "ExportDeclaration : `export` Declaration": "export_declaration",
        "ExportDeclaration : `export` `default` HoistableDeclaration": "export_hoistable",
        "ExportDeclaration : `export` `default` ClassDeclaration": "export_class",
        "ExportDeclaration : `export` `default` AssignmentExpression `;`": "export_default",
    },
    TRY: {
        "TryStatement : `try` Block Catch": "try_catch",
        "TryStatement : `try` Block Finally": "try_finally",
        "TryStatement : `try` Block Catch Finally": "try_catch_finally",
    },
}
SYNTAX = dict.fromkeys(PRODUCTIONS, "Runtime Semantics: Evaluation")
HEADERS = {**OPERATIONS, **SYNTAX}
