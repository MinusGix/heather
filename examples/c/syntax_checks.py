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


LOOPS = """import examples::c::syntax::branches;
import examples::c::syntax::bodies;
import examples::c::tactic::update;
import std::core::result;
import std::data::list::list;

namespace C::Source::Syntax::Branches {
    theorem swapped: command(standard).whole([b"n",b"=",b"fold",b"(",b"n",b",",b"i",b")",b";"]) =
        Ok(Command::assign(b"n",Rhs::invoke(b"fold",[index,limit]))) {
        call
    }

    theorem width_changed: Declaration(standard,
        [b"unsigned",b"i",b"=",b"start",b"(",b")",b",",b"j",b"=",b"n",b";"], init) {
        setup
    }

    theorem reversed: command(standard).whole([b"return",b"i",b"<",b"n",b"?",b"i",b":",b"n",b";"]) =
        Ok(Command::choose(outer,Command::ret(limit),Command::ret(index))) {
        lesser
    }

    theorem extra: command(standard).whole([
        b"for",b"(",b"size_t",b"i",b"=",b"start",b"(",b")",b",",b"j",b"=",b"n",b";",
        b"i",b"<",b"n",b";",b"i",b"++",b";",b")",b"out",b"[",b"i",b"]",b"=",b"j",b";"
    ]) = Ok(Command::block(Command::seq(init,Command::loop(outer,
        Command::seq(Command::store(b"out",index,Raw::variable(b"j")),Command::increment(b"i")))))) {
        count
    }
}
"""


WIDTHS = """import examples::c::typing::widths;
import examples::c::tactic::statements;
import std::core::option;

namespace C::Source::Typing::Widths {
    theorem widened: f(Raw::binary(b">>",a,b)).statements() = Some(early) {
        by c_statements(f(Raw::binary(b">>",a,b)),early)
    }

    theorem narrowed: f(Raw::binary(b">>",Raw::cast(64,a),b)).statements() = Some(late) {
        by c_statements(f(Raw::binary(b">>",Raw::cast(64,a),b)),late)
    }

    theorem subtracted: f(Raw::binary(b"-",a,b)).statements() = Some(sum) {
        by c_statements(f(Raw::binary(b"-",a,b)),sum)
    }
}
"""


def exercise(tmp):
    messages = refuses(tmp / "branches.hthr", BRANCHES, ["misplaced", "absent"], marker="c_else")
    if "an inner if would consume this else" not in messages[0] or "type mismatch" not in messages[1]:
        raise ValueError(messages)
    altered = refuses(tmp / "loops.hthr", LOOPS, ["swapped", "width_changed", "reversed", "extra"],
                      marker="type mismatch")
    if any("type mismatch" not in error for error in altered):
        raise ValueError(altered)
    widths = refuses(tmp / "widths.hthr", WIDTHS, ["widened", "narrowed", "subtracted"], marker="c_statements")
    if any("there is no instance" not in error or "Typing::Typed" not in error for error in widths):
        raise ValueError(widths)
    return len(messages) + len(altered) + len(widths)
