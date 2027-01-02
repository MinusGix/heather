"""Try to swap the schedule, directory entry or postcondition of an actual object."""

from expressions import PREFIX
from field_checks import refuses
from k1 import require
from lift_code import groups, symbol
from select_proof import IMPORTS
from typedefs import lines


def controls(out, pairs):
    source = IMPORTS + """import self::selection;
import std::data::list::list;
import x86::Thread::Encoded;
"""
    goals = []
    for p in pairs:
        row = p.row
        label = f"C::Object::Lift::{p.label}::{symbol(row)}"
        subject = f"{PREFIX}::Revision{p.index}Checked0::subject"
        header = lines(p.info["type_source"]["declarations"])
        size = f"Size32Up::b{p.bits}"
        at, length = row["offset"], row["length"]
        other = "Target::windows" if row["abi"] == "sysv" else "Target::sysv"
        order = f"Select::Order::{p.contract}"
        opposite = "Select::Order::" + ("minimum" if p.contract == "maximum" else "maximum")
        cmov = next(block[0]["offset"] for block in groups(row["lines"]) if block[0]["features"])
        cases = {
            "abi": (f"Select::Executes({other}, {size}, {order}, lines)", "by c_pick"),
            "choice": (f"Select::Executes(abi, {size}, {opposite}, lines)", "by c_pick"),
            "header": (f"Select::ReadsTypes({other}, {header}, {subject})", "certified.types"),
            "cpu": (f"Code::RightWith([], block{cmov})", "by c_decode_block"),
            "symbol": (f'Checked(abi, object, b"", site, {at}, features, lines)', "checked"),
            "offset": (f"Checked(abi, object, name, site, {at + 1}, features, lines)", "checked"),
            "extent": (f"Select::InSystem(abi, {subject}, object, {size}, {order}, {at}, {length - 1}, features)",
                       "certified.on_machine"),
        }
        source += f"\nnamespace {label} {{\n"
        source += f"    theorem enabled: Code::RightWith(features, block{cmov}) {{ by c_decode_block }}\n"
        for key, (goal, proof) in cases.items():
            name = f"reject_{p.index}_{key}"
            goals.append(name)
            source += f"    theorem {name}: {goal} {{ {proof} }}\n"
        source += "}\n"
    errors = refuses(out / "bad.hthr", source, goals, "C::Select::Picks", marker="c_pick")
    for message in errors:
        require("unknown name" not in message and "not in scope" not in message, message)
    return goals
