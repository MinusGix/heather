//! `dimacs <file.cnf>`: print a model, or a trimmed LRAT refutation.
use heather_sat::{Answer, lrat_text, parse_dimacs, solve};

fn main() -> Result<(), String> {
    let path = std::env::args().nth(1).ok_or("usage: dimacs <file.cnf>")?;
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{path}: {e}"))?;
    let (vars, clauses) = parse_dimacs(&text)?;
    match solve(vars, &clauses, u32::MAX).map_err(|e| format!("{e:?}"))? {
        Answer::Refuted(steps) => print!("s UNSATISFIABLE\n{}", lrat_text(&steps)),
        Answer::Satisfiable(m) => {
            let lits: Vec<_> = m.iter().enumerate().map(|(i, &b)| if b { i as i64 + 1 } else { -(i as i64 + 1) }.to_string()).collect();
            println!("s SATISFIABLE\nv {} 0", lits.join(" "));
        }
    }
    Ok(())
}
