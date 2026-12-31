//! The parser must not read a word and forget it: the program would then mean
//! something else than it says. So taking away any word of a program, or
//! writing another name or number in its place, has to give another tree or an
//! error. Whether something reads that part of the tree is up to `readers.rs`.
use heather_syntax_v2::*;
#[path = "std400/shape.rs"]
mod shape;

/// One line for each form that the programs of `heather-k1-cli` don't have.
/// Most are refused later, but the parser takes them.
const FORMS: &str = r#"
export import a::b;
export a::{b, c::d};
fn f(self a: A, b: B) → C { a }
priv fn f.[u](n: Nat) → Nat { n }
spec fn f(n: Nat) → Nat { n }
inst axiom a(n: Nat): n = n;
def x: Nat = 3;
struct P: Sort(3) { a as 0: Nat := 3, b as +: Nat, f(x: A): B }
theorem t(n: Nat): n = n decreases n { q }
record R<A> extends S<A>, T(n) as t { x: Nat }
coinductive S: Sort { head: Nat, tail: S }
inductive T(A: Sort) { C(a: A): T(A), D(Nat, Nat) }
prop inductive P(n: Nat): Nat → Sort { C: P(n, n) }
prop struct Q(n: Nat) { ok: n = n }
priv prop struct R(n: Nat) { ok: n = n }
mutual { inductive A::T { C(b: Nat) } inductive U { D(b: Nat) } }
mutual { prop inductive Even: Nat → Sort { EZ: Even(0) } prop inductive Odd: Nat → Sort { OS(n: Nat, h: Even(n)): Odd(Succ(n)) } }
generate decidable(P);
generate wire(P, 3);
class St<C, H> extends A<C> as a, B<C> { get: C → H, put(c: C): H }
instance<A>(n: Nat) St<A> requires B<A> { get := f, put := λ c => c }
designation + := or;
register omega a::b;
priv register omega a;
section<A: K>(x: A) { fn f(n: A) → A { n } }
namespace N<A>(x: A) { fn f(n: A) → A { n } }
fn f(a: Nat) → (x: Nat, y: Nat) { (a, a) }
fn f { let ⟨a, (b, c)⟩ := d; let { a, b := (c, _), .. } := d; let (a, b) <- d; e }
fn f { have ⟨a, b⟩ := d; e }
fn f { const x: Nat := 3; var y := 4; let mut z: Nat := 5; y := 3; y += 4; return y }
fn f { while a.b(3) decreases d { e; } for x in xs { e; } for xs |x| { e; } e }
fn f { match h: x { [a, ..b] => 1, C { a, b := c, .. } => 2, m + 2 => 3, 4 => 4, _ => 5 } }
fn f { match x generalizing (k, l) as λ y => P { C(a, .., b) with (ih) => 1 } }
fn f { if let h: C(a) := x { 1 } else if k: a < b { 2 } else { 3 } }
fn f { corec S(3) { head => 1, tail => 2 } }
fn f { xs[a..b] ∨ xs[i] ∨ [a, b, ..c] ∨ [a; 3] }
fn f { p with { a = 3, b = 4 } }
fn f { P { a: 3, b: 4 } }
fn f { ∑ i < n, i + ∏ i <= n, i }
fn f { (∀ x, y: A, P) ∧ (∃ x: A, P) ∧ ∥P∥ ∧ |x| <= 3 ∧ ¬P ∧ a ≠ b ∧ a # b }
fn f { @g::<A>(x) ∘ g<A, B>(k := x, y) ≫ h.[u, 3](x)? }
fn f { λ (x: A) (y, z: B) => λ (a, b: C) => Sort(3) }
fn f { f((<- a), (<- b)) }
fn f { calc { a = b := p, <= c := q } }
fn f { rw(h, sym(_, _, g)); apply k(?a, ?b); ?a := x; ?b: P := y; }
fn f { "text" = b"bytes" ∨ 'c' = 0x1f }
linear struct OpenFile { fd: Nat }
priv linear inductive Handle { Mk(fd: Nat) }
mutual { linear inductive LA { A } linear inductive LB { B } }
fn open(d: &mut Disk, p: Nat) → split(d) OpenFile { f }
fn close(d: &mut Disk, f: merge(d) OpenFile) → Unit { u }
fn pin_buf(b: &mut steady Buf) → pin(b) Guard { g }
fn unpin_buf(g: unpin Guard) → Unit { u }
fn pass(x: forward OpenFile) → forward(x) OpenFile { x }
extern C fn c_open(d: &mut Disk, p: Nat) → split(d) OpenFile;
fn use_defer(d: &mut Disk) → Unit { defer close(d, f); defer let _ := close(d, f); defer for x in xs { close(d, x); } u }
"#;

fn snapshot(source: &str) -> Option<Vec<String>> { parse_decl(source).ok().map(|ast| shape::snapshot(&ast)) }

/// The words that `source`, a declaration, could do without.
fn idle(source: &str) -> Vec<String> {
    let Some(tree) = snapshot(source) else { return vec![format!("not a declaration: {source}")] };
    let mut found = vec![];
    let tokens = lex(source);
    for (i, token) in tokens.iter().enumerate() {
        let (from, to) = (token.span.start as usize, token.span.end as usize);
        // Separators at the end of a list, or between members, are optional.
        // In `calc`, `_ <rel> b` is the formatted spelling of `<rel> b`, so check
        // that changing `_` to another identifier produces a different tree.
        let calc_lhs = token.kind == Kind::Hole && source[..from].contains("calc") && tokens.get(i + 1).is_some_and(|next| {
            matches!(next.kind, Kind::Assign | Kind::Eq | Kind::Ne | Kind::Le | Kind::Ge | Kind::Lt | Kind::Gt | Kind::Approx | Kind::Divides | Kind::Iff | Kind::Arrow)
                || matches!(&source[next.span.start as usize..next.span.end as usize], "⊆" | "#")
        });
        let others: &[&str] = match token.kind {
            Kind::Eof | Kind::Comma | Kind::Semi => continue,
            Kind::Ident => &["", "other"],
            Kind::Nat => &["", "77"],
            Kind::Hole if calc_lhs => &["other"],
            _ => &[""],
        };
        for new in others {
            if snapshot(&format!("{} {new} {}", &source[..from], &source[to..])).as_ref() == Some(&tree) {
                found.push(format!("{}«{}»{}", &source[..from], &source[from..to], &source[to..]));
            }
        }
    }
    found
}

#[test]
fn the_parser_forgets_no_word() {
    let mut found: Vec<_> = FORMS.lines().filter(|l| !l.is_empty()).flat_map(idle).collect();
    for file in ["calls", "data", "goals", "lending", "loops", "matches", "notation", "words"] {
        let source = std::fs::read_to_string(format!("{}/../k1-cli/tests/{file}.hthr", env!("CARGO_MANIFEST_DIR"))).unwrap();
        let ast = parse_file(&source);
        assert!(ast.errors.is_empty(), "{file}: {:?}", ast.errors);
        let mut todo = ast.roots.clone();
        while let Some(id) = todo.pop() {
            match &ast[id].kind.item {
                Item::Namespace(_, members) => todo.extend(members),
                _ => found.extend(idle(&source[ast[id].span.start as usize..ast[id].span.end as usize])),
            }
        }
    }
    assert!(found.is_empty(), "the parser reads and forgets:\n{}", found.join("\n"));
}
