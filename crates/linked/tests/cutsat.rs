//! Direct execution tests for the Heather-compiled native x86-64 CutSat
//! solver (`heather_linked::cutsat`, compiled from
//! `lib/native/solver/cutsat_native.hthr`).
#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use heather_linked::cutsat::solve_buffer;

/// Build a flat CutSat buffer header + rows (`n_vars` variables).
/// Each row is `(kind, proof_id, dvd_mod, const_neg, const_mag, coeffs)`.
fn pack_rows(n_vars: u64, rows: &[(u64, u64, u64, u64, u64, &[i64])]) -> Vec<u64> {
    let n_rows = rows.len() as u64;
    let next_id = n_rows;
    let mut out = vec![0, 0, 0, 0, 0, next_id, n_rows, 0];
    for &(kind, pid, dvd_mod, cn, cm, coeffs) in rows {
        assert_eq!(coeffs.len(), n_vars as usize);
        out.push(kind);
        out.push(pid);
        out.push(dvd_mod);
        out.push(cn);
        out.push(cm);
        for &c in coeffs {
            out.push(c as u64);
        }
    }
    out
}

#[test]
fn cutsat_transitivity_unsat() {
    // x - y <= 0, y - z + 1 <= 0, z - x <= 0 -> UNSAT via FM (`SCombLe`)
    let words = pack_rows(3, &[
        (1, 0, 0, 0, 0, &[1, -1, 0]),
        (1, 1, 0, 0, 1, &[0, 1, -1]),
        (1, 2, 0, 0, 0, &[-1, 0, 1]),
    ]);
    let res = solve_buffer(3, &words).expect("should refute transitive cycle");
    assert_eq!(res.leaf_kind, 1, "expected PFalseLe leaf: {res:?}");
    assert!(!res.steps.is_empty());
}

#[test]
fn cutsat_linear_eq_and_ne_clash() {
    // x + y - 10 = 0, x - y - 2 = 0, x - 6 != 0 -> UNSAT
    let words = pack_rows(2, &[
        (2, 0, 0, 1, 10, &[1, 1]),
        (2, 1, 0, 1, 2, &[1, -1]),
        (4, 2, 0, 1, 6, &[1, 0]),
    ]);
    let res = solve_buffer(2, &words).expect("should refute linear system");
    assert_eq!(res.leaf_kind, 4, "expected PFalseNe leaf: {res:?}");
}

#[test]
fn cutsat_parity_contradiction() {
    // 2*x + 2*y - 1 = 0 -> parity leaf (kind 5, g = 2)
    let words = pack_rows(2, &[
        (2, 0, 0, 1, 1, &[2, 2]),
    ]);
    let res = solve_buffer(2, &words).expect("should detect parity contradiction");
    assert_eq!(res.leaf_kind, 5);
    assert_eq!(res.leaf_a, 0);
    assert_eq!(res.leaf_b, 2);
}

#[test]
fn cutsat_gcd_tighten_unsat() {
    // 2*x - 3 <= 0, -2*x + 3 <= 0 -> tighten to x - 1 <= 0 and -x + 2 <= 0 -> 1 <= 0!
    let words = pack_rows(1, &[
        (1, 0, 0, 1, 3, &[2]),
        (1, 1, 0, 0, 3, &[-2]),
    ]);
    let res = solve_buffer(1, &words).expect("should refute via STightenLe");
    assert_eq!(res.leaf_kind, 1);
    assert!(!res.steps.is_empty());
}

#[test]
fn cutsat_u64_mod_dvd_cut_unsat() {
    // 2^64 | (a + b - c) [dvd_mod = 0],
    // a + b - c - (2^64 - 1) <= 0  (i.e. a + b - c < 2^64),
    // -(a + b - c) + 1 <= 0        (i.e. c < a + b)
    // -> 0-mul SDvdCut tightens row 1 to a + b - c <= 0
    // -> FM combines row 1 and row 2 to 1 <= 0!
    let words = pack_rows(3, &[
        (3, 0, 0, 0, 0, &[1, 1, -1]),
        (1, 1, 0, 1, u64::MAX, &[1, 1, -1]),
        (1, 2, 0, 0, 1, &[-1, -1, 1]),
    ]);
    let res = solve_buffer(3, &words).expect("should refute 2^64 wraparound natively");
    assert_eq!(res.leaf_kind, 1, "expected PFalseLe: {res:?}");
    // Verify at least one SDvdCut (tag 9) was emitted.
    assert!(res.steps.chunks_exact(6).any(|s| s[0] == 9), "expected SDvdCut step: {:?}", res.steps);
}

#[test]
fn cutsat_sat_falls_back() {
    // x - y <= 0 is satisfiable -> None
    let words = pack_rows(2, &[
        (1, 0, 0, 0, 0, &[1, -1]),
    ]);
    assert!(solve_buffer(2, &words).is_none());
}

// The constant row in owned_pin_cutsat_tests.hthr. Zero rounds leave
// the input alone. An early contradiction retains the original proof id.
#[test]
fn cutsat_source_example_returns_the_leaf_and_buffer() {
    let input = [0u64, 0, 0, 0, 0, 8, 1, 13, 1, 7, 0, 0, 1];
    let mut untouched = input;
    assert_eq!(heather_linked::cutsat::solve_words(&mut untouched, 0, 1, 0), 0);
    assert_eq!(untouched, input);
    for rounds in [1, 2, 64] {
        let mut words = input;
        assert_eq!(heather_linked::cutsat::solve_words(&mut words, 0, 1, rounds), 1);
        assert_eq!(words, [1, 1, 7, 0, 0, 8, 1, 13, 1, 7, 0, 0, 1]);
    }
}

#[test]
fn cutsat_oversized_factors_stop_before_publishing_a_proof() {
    // The raw word API accepts coefficients beyond the tactic's bound.
    // (0, -1) satisfies both rows. Multiplying by the full 64-bit factors
    // would wrap the x and y terms to zero and leave a false contradiction.
    let mut words = pack_rows(2, &[
        (1, 0, 0, 0, 1, &[4_294_967_305, 455_475_162_366_840_377]),
        (1, 1, 0, 0, 0, &[-4_294_967_287, 1_594_163_068_045_332_025]),
    ]);
    // Leave space for one more row and its six-word proof step.
    words[7] = 8 + 3 * 7;
    words.resize(words[7] as usize + 6, 0);
    let input = words.clone();
    assert_eq!(heather_linked::cutsat::solve_words(&mut words, 2, 3, 64), 3);
    assert_eq!(words, input);
}
