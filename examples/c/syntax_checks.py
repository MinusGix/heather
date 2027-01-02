"""Controls for the statement reader. The tokens in each claim are fixed."""

from field_checks import refuses

BRANCHES = """import examples::c::syntax::branches;
import examples::c::tactic::statement;
import std::core::result;
import std::data::list::list;

namespace C::Source::Syntax::Branches {
    theorem misplaced: command(standard).whole([
        b"if", b"(", b"i", b"<", b"n", b")",
            b"if", b"(", b"i", b"!=", b"k", b")", b"return", b"i", b";",
        b"else", b"return", b"n", b";"
    ]) = Ok(Command::choose(outer, Command::when(inner, Command::ret(index)), Command::ret(limit))) {
        by c_statement(c_else(first, Stmt::when(second, yes), no))
    }

    theorem absent: command(standard).whole([b"return", b"n"]) = Ok(Command::ret(limit)) {
        by c_statement(no)
    }
}
"""


def exercise(tmp):
    messages = refuses(tmp / "branches.hthr", BRANCHES, ["misplaced", "absent"], marker="c_else")
    if "an inner if would consume this else" not in messages[0] or "type mismatch" not in messages[1]:
        raise ValueError(messages)
    return len(messages)
