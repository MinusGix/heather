//! Matrices of different sizes, written as in a book, and what is said where the sizes or the types don't fit.
mod programs;
use programs::{check, wrong_refusals};

const PROGRAM: &str = include_str!("matrices.hthr");

#[test]
fn matrices_are_written_as_in_a_book() {
    let (ok, text) = check("matrices", &[PROGRAM.to_owned()]).remove(0);
    assert!(ok, "{text}");
}

/// The matrices of the library, from a file that imports them.
const IMPORTED: &str = "import std::linear;
theorem steps<K: Semiring>({ m, n, p, q, r: ℕ }, A: Matrix<K, m, n>, B: Matrix<K, n, p>, C: Matrix<K, p, q>, D: Matrix<K, q, r>):
    A * B * C * D ≈ A * (B * (C * D))
{
    calc {
        A * B * C * D ≈ A * B * (C * D) := Matrix::mul_assoc(_, _, _),
        ≈ A * (B * (C * D)) := Matrix::mul_assoc(_, _, _),
    }
}
theorem inside<K: Semiring>({ m, n: ℕ }, A: Matrix<K, m, n>, B, C: Matrix<K, n, n>, h: B ≈ C): A * B ≈ A * C { by rw(h) }
// One step is the other way round.
theorem both_ways<K: Semiring>({ m, n: ℕ }, A, B, C, D: Matrix<K, m, n>, h: A ≈ B, g: C ≈ B, e: C = D): A ≈ D {
    calc { A ≈ B := h, C ≈ B := g, C = D := e }
}
";

#[test]
fn the_library_has_them() {
    let (ok, text) = check("imported-matrices", &[IMPORTED.to_owned()]).remove(0);
    assert!(ok, "{text}");
}

/// A literal could be a line or a grid here, and nothing says which semiring it is about. The search
/// for that stops where it finds two, so the message is about terms that are still there.
#[test]
fn an_instance_with_a_mistake_has_one_message() {
    let grids = "import std::algebra::field;
import std::data::list::list;
import std::num::rat::field;
import std::number::fractions;

struct Grid<K, m: ℕ, n: ℕ> { rows: List<List<K>> }

fn Line(K: Sort, n: ℕ) → Sort { Grid<K, n, 1> }

fn Line::of<K: Semiring>({ n: ℕ }, xs: List<K>) → Line(K, n) { Grid { rows: map(xs, λ x => [x + 0]) } }

instance<K: Semiring, n: ℕ> Operator::FromList<Line(K, n), K> { from_list := λ xs _ => Line::of(xs) }

fn shown<K: CommRing + DecidableField>({ m, n: ℕ }, A: Grid<K, m, n>, b: Line(K, m)) → Bool { true }
";
    let wrong = "instance<K: Semiring, m, n: ℕ> Operator::FromList<Grid<K, m, n>, List<K>> { from_list := λ rows _ => Grid { rows: rows } }\n";
    let rest = |rows: &str| format!("fn orders → Grid<Rat, 2, 2> {{ {rows} }}\ntheorem two_lines: shown(orders, [17, 19]) = true {{ Refl() }}\n");
    let sources = [
        format!("{grids}{}", rest("Grid { rows: [[3, 2], [1, 4]] }")),
        format!("{grids}{wrong}{}", rest("Grid { rows: [[3, 2], [1, 4]] }")),
        format!("{grids}{wrong}{}", rest("[[3, 2], [1, 4]]")),
        format!("{grids}{}", rest("[[3, 2], [1, 4]]")),
    ];
    let found = check("literal-instances", &sources);
    assert!(found[0].0, "{}", found[0].1);
    for ((ok, text), at) in found[1..].iter().zip([":15:59: error: type mismatch\n", ":15:59: error: type mismatch\n", ":15:31: error: type mismatch\n"]) {
        assert!(!ok && text.contains(at) && text.matches("error: ").count() == 1 && !text.contains("panicked"), "{text}");
    }
}

/// Each source, after the program above, and what its message has to say.
const REFUSED: &[(&str, &str)] = &[
    // Goals are printed with the symbols. An entry shows as what the instance of `Index` does.
    ("theorem t<K: Semiring>({ m, n, p: ℕ }, A: Matrix<m, n, K>, B: Matrix<n, p, K>, i, j: ℕ, hi: i < m, hj: j < p): (2 * A * B)ᵀ[j, i] ≈ 0 { ?goal }",
        "goal: (2 * A * B)ᵀ.entry(j, i) ≈ 0\n"),
    // With the proofs in the term, `T[i, j]` is that entry again. Which proofs they are doesn't matter.
    ("theorem t({ m, n: ℕ }, T: Table(m, Succ(n)), i: ℕ, rows: ∀ k: ℕ, k < m, row: i < m): T.at(i, n, Squash::mk(rows(i)), Squash::mk(by omega)) = T[i, 0] { ?goal }",
        "goal: T[i, n] == T[i, 0]\n"),
    ("theorem t<K: Semiring>({ m, n, p, q: ℕ }, A: Matrix<m, n, K>, B: Matrix<n, p, K>, C: Matrix<p, q, K>): A * B * C ≈ A * (B * C) { rw(-Matrix::mul_assoc); ?goal }",
        "goal: A * B * C ≈ A * B * C\n"),
    ("fn t({ m, n, p, q: ℕ }, A: Matrix<m, n, Int>, B: Matrix<p, q, Int>) → Matrix<m, q, Int> {\n    A * B\n}",
        ":9: error: type mismatch\n"),
    ("fn t({ m, n: ℕ }, A: Matrix<m, n, Int>, i: ℕ, h: i < m) → Int { A[i, 2] }",
        "nothing here shows that this position is in range: counterexample to 2 < n [n = 0"),
    ("fn t({ m, n: ℕ }, A: Matrix<m, n, Int>, i: ℕ, h: i < n) → Int { A[i, i] }",
        "nothing here shows that this position is in range: counterexample to i < m [m = 0"),
    // A goal has the short form for the proofs that it finds, and shows others.
    ("theorem t({ m, n: ℕ }, T: Grid(m, n), i, j: ℕ, row: i < m, column: j < n, again: j < n): T[i, j] = T.at((i, j), ⟨row, again⟩) { ?goal }",
        "goal: T[i, j] == Grid::at(T, (i, j), And::mk(row, again))\n"),
    // The instance can also take the place and its proof apart.
    ("struct Board(m, n: ℕ) { cell: ℕ → ℕ → ℕ }
fn Board::at({ m, n: ℕ }, T: Board(m, n), i, j: ℕ, row: i < m, column: j < n) → ℕ { T.cell(i, j) }
instance<m: ℕ, n: ℕ> Operator::Index<Board(m, n), Pair<ℕ, ℕ>, ℕ> {
    within := λ T at => at.fst < m ∧ at.snd < n,
    get := λ T at inside => T.at(at.fst, at.snd, inside.left, inside.right)
}
theorem t({ m, n: ℕ }, T: Board(m, n), p: Pair<ℕ, ℕ>, row: p.fst < m, column: p.snd < n): (∀ i < m, ∀ j < n, T[i, j] = 1) ∧ T[p] = T.cell(3, 4) { ?goal }",
        "goal: (∀ i < m, ∀ j < n, T[i, j] == 1) ∧ T[p] == T.cell(3, 4)\n"),
    ("theorem t<K: Semiring>({ m, n, p, q: ℕ }, A: Matrix<m, n, K>, B, C, D: Matrix<n, p, K>, h: B ≈ C): A * B ≈ A * D { rw(h) }",
        "after `rw` this is left to prove. Write `rw(…);` and then its proof\n"),
    // Which functions can be written like this.
    ("fn first as *<K: Semiring>(x, y: K) → K { x }",
        ":13: error: a function is written `*` for the types that its two values name, and this one names none."),
    ("fn first as ᵀ<K>(x, y: K) → K { x }",
        ":13: error: `ᵀ` takes one value, and this function takes 2\n"),
    ("fn first as *<K>({ m, n: ℕ }, A, B: Matrix<m, n, K>) → Matrix<m, n, K> { A } fn t(A: Matrix<2, 2, Int>) → Matrix<2, 2, Int> { A * A }",
        "error: `*` has two meanings here, `Matrix::mul` from this file and `first` from this file, and they aren't equal by computing\n"),
];

#[test]
fn what_does_not_fit_is_told() { wrong_refusals("matrices-refused", PROGRAM, REFUSED) }
