//! `ring` reads a term the way instances say it.
mod programs;
use programs::{check, wrong_refusals};

#[test]
fn a_file_can_teach_ring_an_operation() {
    let (ok, text) = check("ring", &[include_str!("ring.hthr").to_owned()]).remove(0);
    assert!(ok, "{text}");
}

#[test]
fn an_instance_that_reads_nothing_says_why() {
    let library = "import std::algebra;\nimport std::num;\nimport std::tactic::arith::ring;\naxiom f: Int → Int;\n";
    let read = |params: &str, of: &str, body: &str| format!(
        "inst fn RingExpr::reads_f({{ xs: List<Int> }}, {params}) → RingExpr::Reads<Int>(xs, {of}) {{ {body} }}\ntheorem t(x: Int): f(x) = f(x) + 0 {{ by ring }}");
    let itself = read("{ x: Int }, inst a: RingExpr::Reads<Int>(xs, f(x))", "f(x)", "RingExpr::Reads::mk(a.expr, a.means)");
    let ghost = read("{ x, y: Int }, inst a: RingExpr::Reads<Int>(xs, f(x)), inst b: RingExpr::Reads<Int>(xs, y)", "f(x)", "RingExpr::Reads::mk(a.expr, a.means)");
    wrong_refusals("ring-refusals", library, &[
        ("theorem t(x: Int): f(x) = x { by ring }", "ring failed: the two sides differ by f(x) - x\n"),
        ("theorem t(x, y: Int, h: f(x) = y): f(x) * x = y { by ring(h) }", "ring failed: the two sides differ by "),
        (&itself, "elaboration exceeded its limit (depth)"),
        (&ghost, "the instance `RingExpr::reads_f` can't read a term: nothing says what its parameter 3 is"),
    ]);
}
