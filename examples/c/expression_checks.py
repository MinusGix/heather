"""Rejections for the preprocessed expression reader."""

from field_checks import refuses

BAD = """import examples::c::expr::examples;
import examples::c::expr::ambiguity;
import examples::c::tactic::expression;
import examples::c::tactic::tokens;
import std::core::result;
import std::data::list::list;

namespace C::Source::Precedence::Examples {
    theorem keyword: Name(standard, b"while") { by c_name(b"while") }
    theorem shorthand: Name(standard, b"size_t") { by c_name(b"size_t") }
    theorem absent: TypeName(standard, [b"T"], 32) { by c_typedef(b"T", 32) }
    theorem changed: TypeName(Ambiguity::declared, [b"T"], 64) { by c_typedef(b"T", 64) }
    theorem shadow: Name(Ambiguity::declared, b"T") { by c_name(b"T") }
    theorem wrong_sign: Atom(standard, [b"1"], Raw::number(32, false, 1)) {
        by c_literal(b"1", Raw::number(32, false, 1))
    }
    theorem suffix: Atom(standard, [b"1u"], Raw::number(32, false, 1)) {
        by c_literal(b"1u", Raw::number(32, false, 1))
    }
    theorem fused: tokens.whole(b"--") = Ok([b"--"]) { by c_tokens([([45, 45], [])], b"") }
    theorem split: tokens.whole(b"!=") = Ok([b"!", b"="]) { by c_tokens([([33], []), ([61], [])], b"") }
    theorem spelling: tokens.whole(b"ii") = Ok([b"i"]) { by c_tokens([([105], [])], b"") }

    theorem precedence: Prefix(standard, 0, [b"n", b"+", b"n"],
        Raw::binary(b"+", Raw::variable(b"n"), Raw::variable(b"n")))
    {
        have x := n.variable.direct(n.paren);
        by c_infix(x.open, b"+", x)
    }

    theorem regrouped: expression(standard).whole([b"n", b"-", b"i", b"-", b"c", b"<<", b"n"]) =
        Ok(Raw::binary(b"<<", Raw::binary(b"-", Raw::variable(b"n"),
            Raw::binary(b"-", Raw::variable(b"i"), Raw::variable(b"c"))), Raw::variable(b"n")))
    {
        by c_expression(chain)
    }

    theorem moved: expression(standard).whole([b"n", b"-", b"i", b"-", b"c", b"<<", b"i"]) =
        Ok(Raw::binary(b"<<", difference, Raw::variable(b"n")))
    {
        by c_expression(chain)
    }
}
"""


def exercise(tmp):
    names = ("keyword", "shorthand", "absent", "changed", "shadow", "wrong_sign", "suffix",
             "fused", "split", "spelling", "precedence", "regrouped", "moved")
    errors = refuses(tmp / "bad_terms.hthr", BAD, names, marker="c_name")
    hints = (["expected a name"] * 2 + ["no typedef"] * 2 + ["expected a name"]
             + ["wrong integer spelling"] * 2 + ["check the token boundaries"] * 2
             + ["different source bytes", "operator at the wrong precedence"] + ["type mismatch"] * 2)
    for msg, hint in zip(errors, hints, strict=True):
        if hint not in msg:
            raise ValueError(msg)
    return len(names)
