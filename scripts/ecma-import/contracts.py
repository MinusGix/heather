"""Extract interfaces referenced by the selected algorithms.

Declarations tell us what a call requires, including for operations whose
bodies are outside this model. They do not count as translated algorithms.
"""
from dataclasses import dataclass
import hashlib
import json
import re

import element_table
import module_schema
import namespace_schema
import generator_schema
import syntax_families
import digit_schema
import sv_schema
import identifier_characters
import reserved_schema
import lexical_schema
import strict_schema
import asi_schema
import early_schema
import builtin_schema
import conflict_schema
import module_error_schema
from call_sites import calls
from source import MODULE_METHODS, DECLARATIVE_METHODS, DIRECTORY, RAW_WRITE, INTEGER_MV, INTERNAL_RECEIVERS, INTEGER_RANGE, PARAMETER, POINT_INFO, REVISION, SIZE_NUMBER, SPEC_SHA256, clauses, table as source_table

PATH = DIRECTORY / "contracts.json"
PIN = "2abacf3d9cfa121890709ceea994303ab8bd706bb7e74bf413f45df10e963660"
ORDINARY = "table-essential-internal-methods"
CALLABLE = "table-additional-essential-internal-methods-of-function-objects"
ENVIRONMENTS = "table-abstract-methods-of-environment-records"
MODULES = "table-abstract-methods-of-module-records"


# CodePoint delegates to HexDigits by the chain production rule.
LEXICAL_MV = {
    f"MV[{node}]": (section, node) for node, section in sv_schema.MV.items()
}


def node_type(name):
    # Keep grammar goals separate from code points and Module Records.
    return name + "Node" if name in ("CodePoint", "Module") else name


def needed(algorithms):
    local = {rule.name for rule in algorithms if not rule.receiver and not rule.production}
    named = {site.interface for rule in algorithms for line in rule.steps for site in calls(line)
             if site.kind != "closure"}
    targets = {r.operation for rule in algorithms if rule.clause == RAW_WRITE for r in rule.elements if r.operation}
    # A chain production can invoke an SDO without an explicit source
    # step. Preserve its actual signature even if every call is implicit.
    syntax = {f.grammar.METHOD[r.clause] for r in algorithms
              if (f := syntax_families.BY_CLAUSE.get(r.clause))}
    if any(r.clause == generator_schema.BODY for r in algorithms):
        syntax.add(generator_schema.METHOD)
    if any(r.strings is not None for r in algorithms):
        # Includes the named operands of the unnumbered SV and octal rules.
        syntax.update(LEXICAL_MV)
        syntax.update(("SV", "IsStrict"))
    # Even uncalled concrete methods must refine their abstract contracts.
    methods = {r.header.partition(" (")[0] for r in algorithms if r.clause in DECLARATIVE_METHODS or r.clause in MODULE_METHODS}
    methods.update(r.header.partition(" (")[0] for r in algorithms if r.clause in module_schema.METHODS or r.clause in INTERNAL_RECEIVERS)
    return (named | targets | syntax | methods) - local


def capture(raw, algorithms):
    if hashlib.sha256(raw).hexdigest() != SPEC_SHA256:
        raise ValueError(f"expected unmodified spec.html at tc39/ecma262@{REVISION}")
    text = raw.decode("utf-8")
    selected = needed(algorithms)
    result = {}

    def register(name, kind, clause, offset, header):
        if name in selected:
            if name in result:
                raise ValueError(f"duplicate interface {name}")
            result[name] = {"clause": clause, "kind": kind, "line": 1 + text.count("\n", 0, offset), "header": header}

    # Read just the headers. Parsing the body of, say, Number::toString
    # is independent work and is not required to check its callers.
    for match in re.finditer(r'<emu-clause ([^>]+)>\s*<h1>(.*?)</h1>', text, re.S):
        attrs = dict(re.findall(r'([a-z]+)="([^"]+)"', match[1]))
        kind = {"sdo": "syntax", "numeric method": "numeric", "abstract operation": "operation",
                "host-defined abstract operation": "operation"}.get(attrs.get("type"))
        for name, (clause, _) in LEXICAL_MV.items():
            if attrs.get("id") == clause:
                register(name, "syntax", clause, match.start(2), " ".join(match[2].split()))
        if attrs.get("id") == INTEGER_MV:
            # This SDO has no typed signature. Keep the actual heading.
            register("MV", "syntax", INTEGER_MV, match.start(2), " ".join(match[2].split()))
        if kind:
            header = re.sub(r"^(Static|Runtime) Semantics: ", "", " ".join(match[2].split()))
            name, sep, _ = header.partition(" (")
            if sep and name in selected:
                register(name, kind, attrs["id"], match.start(2), header)
    for table in (ORDINARY, CALLABLE, ENVIRONMENTS, MODULES):
        matches = list(re.finditer(rf'<emu-table id="{table}"[^>]*>(.*?)</emu-table>', text, re.S))
        if len(matches) != 1:
            raise ValueError(f"expected one #{table}")
        section, = matches
        for row in re.finditer(r"<tr\b[^>]*>(.*?)</tr>", section[1], re.S):
            cells = [" ".join(s.split()) for s in re.findall(r"<td>(.*?)</td>", row[1], re.S)]
            if not cells:
                continue
            if len(cells) != 3:
                raise ValueError(f"{table}: unexpected method table")
            if table in (ENVIRONMENTS, MODULES):
                header = cells[0]
                name = header.partition(" (")[0]
            else:
                name, header = cells[:2]
                header = header.replace("<b>→</b>", "→").replace("<em>any</em>", "any")
            register(name, "method", table, section.start(1) + row.start(), header)
    if missing := selected - result.keys():
        raise ValueError(f"missing call contracts: {sorted(missing)}")
    origins = {key: 1 + text.count("\n", 0, text.index(body)) for key, body in clauses(text).items()}
    tables = {name: 1 + text.count("\n", 0, text.index(source_table(text, name)))
              for name in (element_table.TABLE, *module_schema.TABLES)}
    output = {"revision": REVISION, "notice": "© 2026 Ecma International. See LICENSE-ECMA.",
              "origins": origins, "tables": tables,
              **{f.table: f.grammar.source(text)[1] for f in syntax_families.FAMILIES},
              "lexical_errors": lexical_schema.source(text)[1],
              "digits": digit_schema.source(text)[1],
              "string_values": sv_schema.source(text)[1],
              "identifier_characters": identifier_characters.source(text)[1],
              "identifier_restrictions": reserved_schema.source(text)[1],
              "strictness": strict_schema.source(text)[1],
              "semicolons": asi_schema.source(text)[1],
              "early_errors": early_schema.source(text)[1],
              "scope_errors": conflict_schema.source(text)[1],
              "module_errors": module_error_schema.source(text)[1],
              "interfaces": result}
    return json.dumps(output, ensure_ascii=False, indent=2) + "\n"


def pinned(path=PATH):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != PIN:
        raise ValueError(f"changed {PATH.name}, check against the full source with --source")
    return data.decode("utf-8")


# These are interface types, not encodings of JavaScript expressions.
# Keep a disjunction until the algorithm has enough information to
# discharge a refinement (e.g. a Value passed to Number::equal).
TYPES = {
    builtin_schema.BEHAVIOUR: "BuiltinBehaviour", "a built-in function object": "BuiltinFunction",
    "an ECMAScript language value or ~empty~": "Value|Empty",
    "either an ECMAScript language value or ~empty~": "Value|Empty",
    "a return completion or a throw completion": "ReturnCompletion|ThrowCompletion",
    "a throw completion or a return completion": "ReturnCompletion|ThrowCompletion",
    "a Completion Record": "Completion", "an Iterator Record": "Iterator",
    "an Object that conforms to the IteratorResult interface": "IteratorResult",
    "one of ~suspended-start~, ~suspended-yield~, or ~completed~": "ValidatedState",
    "~non-generator~, ~sync~, or ~async~": "GeneratorKind",
    "a Generator": "Generator", "a String or ~empty~": "String|Empty",
    "an Abstract Closure with no parameters": "Closure0",
    "a |FunctionBody| Parse Node or an Abstract Closure with no parameters": "FunctionBody|Closure0",
    "a List of Iterator Records": "List<Iterator>",
    "either an Object or ~done~": "Object|Done",
    "either an ECMAScript language value or ~done~": "Value|Done",
    "any value except a Completion Record": "NonCompletion", "a normal completion": "NormalCompletion",
    "a List of byte values": "List<u8>", "a Number or a BigInt": "Number|BigInt",
    "a DataView": "DataView", "a DataView With Buffer Witness Record": "ViewWitness",
    "a TypedArray With Buffer Witness Record": "TypedWitness", "a TypedArray or a DataView": "TypedArray|DataView",
    "a Number or *undefined*": "Number|Undefined",
    "an Array": "Array", "an Array exotic object": "Array",
    "a TypedArray": "TypedArray", "a TypedArray element type": "ArrayElement",
    "an ArrayBuffer or SharedArrayBuffer": "ArrayBuffer",
    "an ArrayBuffer or a SharedArrayBuffer": "ArrayBuffer",
    "a constructor": "Function", "a SharedArrayBuffer": "ArrayBuffer",
    "a non-negative integer or +&infin;": "FunctionLength",
    "a property key or Private Name": "Key|PrivateName",
    "a non-negative integer or ~empty~": "Index|Empty",
    "a Shared Data Block": "SharedBlock", "an agent signifier": "AgentId",
    "~seq-cst~ or ~unordered~": "ReadOrder",
    "~seq-cst~, ~unordered~, or ~init~": "MemoryOrder",
    "0 or 1": "BinaryDigit", "`&amp;`, `^`, or `|`": "BitwiseOperator",
    "an internal slot name": "SlotName",
    "an Object or *null*": "Object|Null", "an Object or *undefined*": "Object|Undefined",
    "a List of names of internal slots": "List<SlotName>",
    "a List of internal slot names": "List<SlotName>",
    "a List of property keys": "List<Key>", "a List of Strings": "List<String>",
    "~string~ or ~symbol~": "KeyKind",
    "~key~, ~value~, or ~key+value~": "EnumerationKind",
    "~all~ or ~property-key~": "ListDomain",
    "a List of either ECMAScript language values or ~empty~": "List<SetCell>",
    "a code unit": "CodeUnit", "a code point": "CodePoint", "a Unicode code point": "CodePoint",
    "a sequence of Unicode code points": "List<CodePoint>", "a List of code points": "List<CodePoint>",
    SIZE_NUMBER: "SizeNumber", "an integral Number": "IntegralNumber",
    POINT_INFO: "PointInfo", INTEGER_RANGE: "IntegerOrInfinity",
    "a non-negative integer": "Index", "a non-negative integer or ~not-found~": "Index|NotFound",
    "an ECMAScript language value": "Value",
    "an ECMAScript language value, but not a Number": "NonNumber",
    "a Number": "Number", "a Symbol": "Symbol", "a BigInt": "BigInt", "a Boolean": "Boolean",
    "a String": "String", "an Object": "Object", "a function object": "Function",
    "an arguments exotic object": "Arguments",
    namespace_schema.FIXED: "ImmutableObject", "*null*": "Null",
    "a Proxy exotic object": "Proxy", "an ordinary object": "Object",
    "an Object, *null*, or *undefined*": "Object|Null|Undefined",
    "either a function object or *undefined*": "Function|Undefined",
    "a Reference Record": "Reference", "a Super Reference Record": "SuperReference",
    "a Reference Record or an ECMAScript language value": "Reference|Value",
    "a property key": "Key", "a Private Name": "PrivateName", "a PrivateElement": "PrivateElement",
    "a PrivateElement or ~empty~": "PrivateElement|Empty",
    "a ClassFieldDefinition Record": "ClassField",
    "an ECMAScript function object or a built-in function object": "Function",
    "a property key or a Private Name": "Key|PrivateName",
    "either a Property Descriptor or *undefined*": "Descriptor|Undefined",
    "a Property Descriptor or *undefined*": "Descriptor|Undefined",
    "a Property Descriptor": "Descriptor", "a List of ECMAScript language values": "List<Value>",
    "a Script Record, a Module Record, or *null*": "Script|Module|Null",
    "~lexical-this~ or ~non-lexical-this~": "ThisKind",
    "a Declarative Environment Record": "DeclarativeEnvironment", "*false*": "Boolean", "*true*": "Boolean",
    "a Module Environment Record": "ModuleEnvironment", "a Module Record": "Module",
    "a List of ImportEntry Records": "List<ImportEntry>", "a Cyclic Module Record": "CyclicModule",
    "a ModuleRequest Record": "ModuleRequest", "a ModuleRequest Record or *null*": "ModuleRequest|Null",
    "a List of ImportAttribute Records": "List<ImportAttribute>",
    "a List of ModuleRequest Records": "List<ModuleRequest>", "a List of ExportEntry Records": "List<ExportEntry>",
    "ECMAScript source text": "CodePoints", "anything": "Any", "a grammar symbol": "GrammarSymbol",
    "a Source Text Module Record or a non-empty List of *SyntaxError* objects": "SourceTextModule|SyntaxErrors",
    "an instance of a concrete subclass of Module Record": "Module",
    "a Module Namespace Object": "NamespaceObject", "a module namespace exotic object": "NamespaceObject",
    module_schema.MODULE_LIST: "List<SourceTextModule>",
    module_schema.VISITED: "List<ResolvePair>", module_schema.RESOLUTION: "ResolvedBinding|Null|Ambiguous",
    "a ModuleRequest Record or a LoadedModuleRequest Record": "ModuleRequest|LoadedModuleRequest",
    "an Environment Record": "Environment", "an Environment Record or *null*": "Environment|Null",
    "an Environment Record or *undefined*": "Environment|Undefined",
    "a PrivateEnvironment Record or *null*": "PrivateEnvironment|Null", "an ECMAScript function object": "PlainFunction",
    "a Realm Record": "Realm", "a Function Environment Record": "FunctionEnvironment", "a PrivateEnvironment Record": "PrivateEnvironment",
    "an integer in the inclusive interval from 2 to 36": "Radix",
    "a String or a sequence of Unicode code points": "String|CodePoints",
    "a nonterminal in one of the ECMAScript grammars": "GrammarGoal",
    "a Parse Node or a non-empty List of *SyntaxError* objects": "Node|SyntaxErrors",
    "a BigInt or *undefined*": "BigInt|Undefined",
    "a Boolean or *undefined*": "Boolean|Undefined",
    "either a Boolean or *undefined*": "Boolean|Undefined",
    "either a Number or a BigInt": "Number|BigInt",
    "a Number, a BigInt, or *undefined*": "Number|BigInt|Undefined",
    "a List of Parse Nodes": "List<Node>",
    "a Parse Node": "Node", "an |Expression| Parse Node": "Expression",
    "an |IdentifierName| Parse Node": "IdentifierName",
    "an |AssignmentExpression| Parse Node, an |Initializer| Parse Node, or an |Expression| Parse Node":
        "AssignmentExpression|Initializer|Expression",
    "~string~ or ~number~": "Hint", "~unused~": "Unused", "*undefined*": "Undefined",
    "~simple~, ~web-compat~, or ~invalid~": "TargetType",
}
SLOTS = {
    "List of property keys": "List<Key>",
    "_propertyKey_": "Key", "_PropertyDescriptor_": "Descriptor", "_value_": "Value", "_Receiver_": "Value",
    "any": "Value", "a List of any": "List<Value>", "Object | Null": "Object|Null",
    "Boolean": "Boolean", "Undefined | Property Descriptor": "Descriptor|Undefined",
}


@dataclass(frozen=True)
class Contract:
    kind: str
    receiver: str
    inputs: tuple[str, ...]
    required: int
    result: str
    completion: bool
    clause: str
    declared_result: str = ""


def contract(name, kind, clause, header):
    """Read the checked header or the signature column of an internal method."""
    if name in LEXICAL_MV:
        origin, receiver = LEXICAL_MV[name]
        if kind != "syntax" or clause != origin or header != "Static Semantics: MV":
            raise ValueError(f"expected the mathematical value of {receiver}")
        return Contract(kind, node_type(receiver), (), 0, "MathematicalValue", False, clause)
    if name == "MV":
        if kind != "syntax" or clause != INTEGER_MV or header != "Runtime Semantics: MV":
            raise ValueError("expected the mathematical value of StringIntegerLiteral")
        return Contract(kind, "StringIntegerLiteral", (), 0, "MathematicalValue", False, clause)
    if name.startswith("[[") and clause not in INTERNAL_RECEIVERS:
        args, arrow, out = header.partition(") → ")
        if not arrow or not args.startswith("(") or kind != "method":
            raise ValueError(f"{name}: expected internal method signature")
        inputs = tuple(SLOTS[s] for s in args[1:].strip().split(", ") if s)
        return Contract(kind, "Function" if name == "[[Call]]" else "Object", inputs, len(inputs),
                        SLOTS[out], True, clause)

    prefix, sep, rest = header.partition(" ( ")
    args, colon, out = rest.partition("): ")
    if not sep or not colon or name != prefix:
        raise ValueError(f"{name}: invalid signature {header}")
    inputs = []
    optional = 0
    for arg in re.split(r", (?=(?:optional )?_\w+_: |$)", args):
        if arg:
            param, sep, ty = arg.partition(": ")
            if param.startswith("optional "):
                optional += 1
                param = param.removeprefix("optional ")
            elif optional:
                raise ValueError(f"{name}: required parameter after an optional one")
            if not sep or not PARAMETER.fullmatch(param):
                raise ValueError(f"{name}: invalid parameter {arg}")
            inputs.append(TYPES[ty])
    receiver = {"method": "Module" if clause == MODULES else "Environment", "syntax": "Node"}.get(kind, "")
    if name == "StringNumericValue":
        if kind != "syntax" or clause != "sec-runtime-semantics-stringnumericvalue":
            raise ValueError("expected the numeric value of StringNumericLiteral")
        receiver = "StringNumericLiteral"
    checked = re.fullmatch(r"either a normal completion containing (.*?),? or (?:a throw|an abrupt) completion", out)
    if not checked and (clause in INTERNAL_RECEIVERS or clause in DECLARATIVE_METHODS or clause in MODULE_METHODS):
        checked = re.fullmatch(r"a normal completion containing (.+)", out)
    if (name, out) in (("ReturnCompletion", "a return completion"), ("ThrowCompletion", "a throw completion")):
        # A constructor supplies the record itself to its caller. Throwing
        # happens when the caller propagates it with ReturnIfAbrupt.
        result, completion = name, False
    elif out == "a throw completion":
        result, completion = "Never", True
    elif name in ("IteratorClose", "IteratorCloseAll", "UpdateEmpty") and out == "a Completion Record":
        # Preserve normal values, transfers of control and throws alike.
        result, completion = "Completion", True
    elif name == "Evaluation" and out == "a Completion Record":
        # The default use is an expression operand. GeneratorStart uses
        # the full completion contract for its FunctionBody branch.
        result, completion = "Reference|Value", True
    else:
        result, completion = TYPES[checked[1] if checked else out], bool(checked)
    if clause == generator_schema.YIELD:
        # A resumed GeneratorYield returns its message. The String, Map
        # and Set iterators send ~empty~. Keep the declaration visible
        # beside the wider domain used for checking callers.
        if (name, result, completion, inputs, optional) != ("GeneratorYield", "Value", True, ["IteratorResult"], 0):
            raise ValueError("review the GeneratorYield normal result against the new signature")
        return Contract(kind, receiver, tuple(inputs), 1, "Value|Empty", True, clause, result)
    return Contract(kind, receiver, tuple(inputs), len(inputs) - optional, result, completion, clause)


def catalog(data, algorithms):
    external = json.loads(data)
    interfaces = external["interfaces"]
    if external["revision"] != REVISION or interfaces.keys() != needed(algorithms):
        raise ValueError("the interface selection does not match this edition")
    result = {}
    try:
        for name, item in interfaces.items():
            result[name] = contract(name, item["kind"], item["clause"], item["header"])
        for rule in algorithms:
            if rule.production or "): " not in rule.header:  # An untyped built-in function
                continue
            if rule.clause in INTERNAL_RECEIVERS:
                method = rule.header.partition(" (")[0]
                specific = contract(method, "method", rule.clause, rule.header)
                expected = result[method]
                if (expected.kind != "method" or expected.receiver != "Object" or not specific.completion
                        or specific.inputs != expected.inputs or specific.required != expected.required
                        or not set(specific.result.split("|")) <= set(expected.result.split("|"))):
                    raise ValueError(f"{rule.name}: incompatible internal method declaration")
                result[rule.name] = Contract("method", TYPES[INTERNAL_RECEIVERS[rule.clause]], specific.inputs,
                                             specific.required, specific.result, True, rule.clause)
            elif rule.clause in DECLARATIVE_METHODS or rule.clause in MODULE_METHODS:
                owner = "Module" if rule.clause in MODULE_METHODS else "Declarative"
                method = rule.header.partition(" (")[0]
                specific = contract(method, "method", rule.clause, rule.header)
                expected = result[method]
                # A normal-only method refines the possibility of a throw.
                # WithBaseObject and the module GetThisBinding return undefined.
                allows = set(expected.result.split("|"))
                if "Value" in allows:
                    allows.add("Undefined")
                if (expected.kind != "method" or expected.clause != ENVIRONMENTS
                        or specific.inputs != expected.inputs or specific.required != expected.required
                        or specific.completion != expected.completion
                        or not set(specific.result.split("|")) <= allows):
                    raise ValueError(f"{rule.name}: incompatible {owner.lower()} method declaration")
                result[rule.name] = Contract("method", owner + "Environment", specific.inputs,
                                             specific.required, specific.result, specific.completion, rule.clause)
            elif rule.clause in module_schema.METHODS:
                method = rule.header.partition(" (")[0]
                specific = contract(method, "method", rule.clause, rule.header)
                expected = result[method]
                if (expected.kind != "method" or expected.clause != MODULES or expected.receiver != "Module"
                        or specific.inputs != expected.inputs or specific.required != expected.required
                        or specific.result != expected.result or specific.completion != expected.completion):
                    raise ValueError(f"{rule.name}: incompatible module method declaration")
                result[rule.name] = Contract("method", module_schema.RECORDS[rule.clause], specific.inputs,
                                             specific.required, specific.result, specific.completion, rule.clause)
            elif rule.receiver:
                # The current concrete method declarations even retain the
                # parameter names in the abstract method table.
                if interfaces[rule.name]["header"] != rule.header:
                    raise ValueError(f"{rule.name}: incompatible environment method declaration")
            else:
                kind = "numeric" if "::" in rule.name else "operation"
                result[rule.name] = contract(rule.name, kind, rule.clause,
                                             rule.header.removeprefix("Static Semantics: "))
    except KeyError as e:
        raise ValueError(f"unsupported interface type or missing field {e}") from e
    return result
