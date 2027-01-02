"""Rejections for the preprocessed expression reader."""

from expressions import IMPORTS, PREFIX, certificate, certificate_pair
from field_checks import refuses
from k1 import check
from rapid import slice_proof

BAD = """import examples::c::expr::examples;
import examples::c::expr::ambiguity;
import examples::c::tactic::hex;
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
    theorem malformed: Atom(standard, [b"0X1g"], Raw::number(32, true, Numeral::value(16, [1, 6]))) {
        by c_hex([], 0)
    }
    theorem digit: Atom(standard, [b"0xF02"], Raw::number(32, true, Numeral::value(16, [15, 2, 0]))) {
        by c_hex([], 3)
    }
    theorem ignored: Atom(standard, [b"0x1FF"], Raw::number(32, true, Numeral::value(16, [15, 15]))) {
        by c_hex([1], 3)
    }
    theorem top: Atom(standard, [b"0x80000000"], Raw::number(32, true, Numeral::value(16, [8,0,0,0,0,0,0,0]))) {
        by c_hex([], 3)
    }
    theorem wider: Atom(standard, [b"0xFFFFFFFF"], Raw::number(64, true, Numeral::value(16, [15,15,15,15,15,15,15,15]))) {
        by c_hex([], 3)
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


def generated(tmp):
    # Ordinary source bytes. The tests include a typedef-sensitive expression
    # and the exact arithmetic of compressBound_z with a line break.
    samples = [
        (b"n - i - c << n", []),
        (b"(T)-1", []),
        (b"(T)-1", [(b"T", 32)]),
        (b"(uint64_t)__builtin_popcountll(xs[i])", []),
        (b"(uint64_t)xs[i]*ys[i]", []),
        (b"xs->next->size_t", []),
        (b"((lo) + (hi - lo) / 2)", []),
        (b"sourceLen + (sourceLen >> 12) + (sourceLen >> 14) +\n    (sourceLen >> 25) + 13", []),
        (b"(uLong)bound != bound", [(b"uLong", 32)]),
        (b"(unsigned int)(n / 3) | (unsigned char)i ^ 0xff", []),
        (b"(unsigned)(i + 2)", []),
    ]
    main, _ = certificate_pair(b"i < n && xs[i] != c", b"(i<n) && (xs[i] != c)\n")
    roots = [f"{PREFIX}::Change::elaboration"]
    pieces = [main]
    for i, (data, extra) in enumerate(samples):
        label = f"Example{i}"
        pieces.append(certificate(data, extra, label)[0].removeprefix(IMPORTS))
        roots.append(f"{PREFIX}::{label}::parsed")
    path = tmp / "expressions.hthr"
    path.write_text("\n".join(pieces))
    wire = path.with_suffix(".k1")
    check(path, wire=wire, seconds=300, arena_fuel=3_000_000_000)
    slice_proof(path, wire, roots, allow_partial=False, ref_fuel=40_000_000)
    bad, _ = certificate_pair(b"n - i - c", b"n - (i - c)")
    refuses(tmp / "regroup.hthr", bad, "same", "the expression trees differ", marker="c_same_tree")
    reserved, _ = certificate(b"(while)-1", [(b"while", 32)])
    refuses(tmp / "reserved.hthr", reserved, "alias0", "expected a name", marker="c_name")
    for data in [b"", b"i;", b"(i", b"x[i", b"x i", b"p->", b"x+-1", b"a?b:c", b"0x", b"077",
                 b"1u", b"x--", b"(size_t)-2", b"f()", b"x /* open", b"0x10000000000000000"]:
        try:
            certificate(data)
        except (ValueError, RuntimeError):
            continue
        raise ValueError(f"unexpected proposal for {data!r}")
    return 2


def exercise(tmp):
    names = ("keyword", "shorthand", "absent", "changed", "shadow", "wrong_sign", "suffix",
             "malformed", "digit", "ignored", "top", "wider",
             "fused", "split", "spelling", "precedence", "regrouped", "moved")
    errors = refuses(tmp / "bad_terms.hthr", BAD, names, marker="c_name")
    hints = (["expected a name"] * 2 + ["no typedef"] * 2 + ["expected a name"]
             + ["wrong integer spelling"] * 2
             + ["bad hexadecimal", "wrong digit sequence", "cannot omit"] + ["wrong hexadecimal width"] * 2
             + ["check the token boundaries"] * 2
             + ["different source bytes", "operator at the wrong precedence"] + ["type mismatch"] * 2)
    for msg, hint in zip(errors, hints, strict=True):
        if hint not in msg:
            raise ValueError(msg)
    return len(names) + generated(tmp)
