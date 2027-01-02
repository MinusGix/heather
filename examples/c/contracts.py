"""Instantiate existing Heather proofs for a checked definition.

Each choice names a theorem with a hypothesis about the reader. The
checker decides if that theorem applies to the actual program.
"""

from dataclasses import dataclass
import re

from compile_commands import Unsupported


@dataclass(frozen=True)
class Contract:
    module: str
    statement: str
    proof: str
    mode: str = "function"


CONTRACTS = {
    "find_byte": Contract("search", "First", "search"),
    "lower_bound": Contract("search", "Lower", "lower"),
    "checksum": Contract("folds", "Checksum32", "check_sum"),
    "sum": Contract("folds", "Sum64", "widen"),
    "dot": Contract("folds", "Product", "product"),
    "count_bits": Contract("folds", "Count", "population_count"),
    "fnv1a": Contract("folds", "Mix", "mix"),
    "gz_intmax": Contract("zlib", "IntMax", "int_max"),
    "compressBound_z": Contract("zlib", "Saturates", "saturates"),
    "compressBound": Contract("zlib", "LP64", "wide"),
    "copy_bytes": Contract("memory", "Copy", "copy", "procedure"),
    "write_be32": Contract("network", "Put32", "put32", "procedure"),
    "copy_find": Contract("memory", "ReadBack", "read_back", "driver"),
}


ORDERS = ("minimum", "maximum")
INFER_FOLD = "infer-fold"
INFER_PATHS = "infer-paths"


@dataclass(frozen=True)
class Fold:
    seed: str
    step: str


def proof_mode(key):
    if key in ORDERS or key in (INFER_FOLD, INFER_PATHS) or isinstance(key, Fold):
        return "function"
    return CONTRACTS[key].mode


def environment(types):
    extra = "".join(f'(b"{name}", {bits}), ' for name, bits in types)
    return f"[{extra}..Source::standard]" if extra else "Source::standard"


def types_for(detail):
    if "type_source" in detail:
        return f'Header::{detail["function"]}.types()'
    return environment(detail["typedefs"].items())


def subject(detail):
    name = detail["function"]
    env = types_for(detail)
    return (f"    fn Subject::{name} → Contract::Input {{\n"
            f'        Contract::Input::mk({env}, b"{name}", Expanded::{name})\n    }}')


def verification(key, target, detail, definition=b"", *, parsed=False):
    """Keep the new proof and the original rule in different namespaces."""
    rule = CONTRACTS[key]
    name = detail["function"]
    inputs = f"Subject::{name}"
    # With GCC there is no independent Clang graph. Check the literal
    # source against the rule directly. Unfolding .get on the computed
    # graph again here would repeat a full parse during conversion.
    hypotheses = "Refl()" if "gcc" in detail and not parsed else f"Parsed::{name}"
    subjects = [subject(detail)]
    if key == "find_byte" and re.search(rb"\bif\s*\(", definition):
        # A hint for the choice of theorem. The early-return rule checks
        # the entire statement tree and both occurrences of the result.
        rule = Contract("early", "First", "early")
        hypotheses = "Refl()"
    elif key == "compressBound":
        if detail["imports"] != ["compressBound_z"]:
            raise Unsupported("the compressBound proof requires the local definition of compressBound_z")
        subjects.append(subject(detail["dependencies"]["compressBound_z"]))
        inputs += ", Subject::compressBound_z"
        hypotheses += ", Refl(), Refl()" if "gcc" in detail and not parsed else ", Parsed::compressBound_z, Refl()"
        if target in ("windows", "mingw"):
            rule = Contract("zlib", "LLP64", "narrow")
    elif key == "write_be32" and detail["mode"] == "word_copy":
        rule = Contract("network", "ViaCopy", "via_copy")
        inputs += f", Imported::{name}.explicit_static"
    elif key in ("copy_bytes", "write_be32"):
        hypotheses = f"Imported::{name}, Parsed::{name}, Refl()"
    statement = f"Contract::{rule.statement}({inputs})"
    detail["contract"] = {"name": key, "statement": statement,
                          "rule": f"examples/c/contract/{rule.module}.hthr", "theorem": "C::Candidate::verified"}
    subjects.append(f"    theorem verified: {statement} {{\n"
                    f"        Contract::{rule.proof}({inputs}, {hypotheses})\n    }}")
    return f"import examples::c::contract::{rule.module};", subjects
