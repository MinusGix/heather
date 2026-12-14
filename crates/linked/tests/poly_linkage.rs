//! Live x86-64 execution tests for polymorphic typeclass-driven `owned fn`
//! kernels compiled and linked from `lib/native/data/poly_data_native.hthr`:
//! - Generic `Monoid<T>(op)` segment tree (`segtree_poly_{set,query}`):
//!   * `poly_segtree_sum_{set,query}` (`&mut [u64]` / `&[u64]`, wrapping sum)
//!   * `poly_segtree_min_{set,query}` (`&mut [u64]` / `&[u64]`, unsigned min)
//!   * `poly_segtree_i64_{set,query}` (`&mut [i64]` / `&[i64]`, signed sum)
//! - Generic `Cmp<T> + Default<T>` Eytzinger lower bound (`eytzinger_poly_lower_bound`):
//!   * `poly_eytz_lb_u64` (`&[u64], u64 -> u64`)
//!   * `poly_eytz_lb_u32` (`&[u32], u32 -> u64`)
//!   * `poly_eytz_lb_i64` (`&[i64], i64 -> u64`, signed two's-complement order)
#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use heather_linked::owned;

fn build_eytzinger<T: Copy + Default>(sorted: &[T]) -> Vec<T> {
    fn go<T: Copy>(sorted: &[T], out: &mut [T], i: usize, k: usize) -> usize {
        if i >= out.len() {
            return k;
        }
        let k = go(sorted, out, 2 * i, k);
        out[i] = sorted[k];
        go(sorted, out, 2 * i + 1, k + 1)
    }
    let mut out = vec![T::default(); sorted.len() + 1];
    let placed = go(sorted, &mut out, 1, 0);
    assert_eq!(placed, sorted.len());
    out
}

#[test]
fn poly_segtree_sum_u64_executes() {
    let mut empty = [0u64; 1];
    assert_eq!(owned::poly_segtree_sum_set(&mut empty, 0, 99), 0);
    assert_eq!(owned::poly_segtree_sum_query(&empty, 0, 1), 0);

    // Non-power-of-two n = 7 -> flat 2*n = 14 buffer.
    let n = 7usize;
    let mut tree = vec![0u64; 2 * n];
    let mut model = vec![0u64; n];
    let initial = [10u64, 3, 25, 7, 15, 100, 42];
    for (i, &v) in initial.iter().enumerate() {
        assert_eq!(owned::poly_segtree_sum_set(&mut tree, i as u64, v), 1);
        model[i] = v;
    }
    assert_eq!(owned::poly_segtree_sum_set(&mut tree, n as u64, 1), 0);

    for l in 0..=n {
        for r in 0..=(n + 2) {
            let hi = r.min(n);
            let expected: u64 = if l < hi {
                model[l..hi].iter().fold(0u64, |a, &x| a.wrapping_add(x))
            } else {
                0
            };
            assert_eq!(
                owned::poly_segtree_sum_query(&tree, l as u64, r as u64),
                expected,
                "sum query [{l}, {r})"
            );
        }
    }

    // Point updates and re-verification.
    assert_eq!(owned::poly_segtree_sum_set(&mut tree, 2, u64::MAX), 1);
    model[2] = u64::MAX;
    assert_eq!(owned::poly_segtree_sum_set(&mut tree, 5, 1), 1);
    model[5] = 1;
    for l in 0..=n {
        for r in l..=n {
            let expected: u64 = model[l..r].iter().fold(0u64, |a, &x| a.wrapping_add(x));
            assert_eq!(owned::poly_segtree_sum_query(&tree, l as u64, r as u64), expected);
        }
    }
}

#[test]
fn poly_segtree_min_u64_executes() {
    assert_eq!(owned::poly_segtree_min_query(&[], 0, 0), u64::MAX);
    assert_eq!(owned::poly_segtree_min_query(&[0], 0, 1), u64::MAX);

    // Non-power-of-two n = 9 -> flat 2*n = 18 buffer initialized to unit.
    let n = 9usize;
    let mut tree = vec![u64::MAX; 2 * n];
    let mut model = vec![u64::MAX; n];
    let initial = [50u64, 12, 99, 4, 77, 18, 3, 61, 25];
    for (i, &v) in initial.iter().enumerate() {
        assert_eq!(owned::poly_segtree_min_set(&mut tree, i as u64, v), 1);
        model[i] = v;
    }

    for l in 0..=n {
        for r in 0..=(n + 2) {
            let hi = r.min(n);
            let expected = if l < hi {
                model[l..hi].iter().copied().min().unwrap_or(u64::MAX)
            } else {
                u64::MAX
            };
            assert_eq!(
                owned::poly_segtree_min_query(&tree, l as u64, r as u64),
                expected,
                "min query [{l}, {r})"
            );
        }
    }

    // Update minimum leaf upwards and another leaf downwards.
    assert_eq!(owned::poly_segtree_min_set(&mut tree, 6, 80), 1);
    model[6] = 80;
    assert_eq!(owned::poly_segtree_min_set(&mut tree, 1, 0), 1);
    model[1] = 0;
    for l in 0..=n {
        for r in l..=n {
            let expected = model[l..r].iter().copied().min().unwrap_or(u64::MAX);
            assert_eq!(owned::poly_segtree_min_query(&tree, l as u64, r as u64), expected);
        }
    }
}

#[test]
fn poly_segtree_i64_executes_with_negative_values() {
    assert_eq!(owned::poly_segtree_i64_query(&[], 0, 1), 0);

    let n = 7usize;
    let mut tree = vec![0i64; 2 * n];
    let mut model = vec![0i64; n];
    let initial = [-100i64, 25, -40, 0, 17, -999, 500];
    for (i, &v) in initial.iter().enumerate() {
        assert_eq!(owned::poly_segtree_i64_set(&mut tree, i as u64, v), 1);
        model[i] = v;
    }

    for l in 0..=n {
        for r in 0..=(n + 2) {
            let hi = r.min(n);
            let expected: i64 = if l < hi {
                model[l..hi].iter().fold(0i64, |a, &x| a.wrapping_add(x))
            } else {
                0
            };
            assert_eq!(
                owned::poly_segtree_i64_query(&tree, l as u64, r as u64),
                expected,
                "i64 sum query [{l}, {r})"
            );
        }
    }

    // Two's-complement boundary values.
    assert_eq!(owned::poly_segtree_i64_set(&mut tree, 0, i64::MIN), 1);
    model[0] = i64::MIN;
    assert_eq!(owned::poly_segtree_i64_set(&mut tree, 6, i64::MAX), 1);
    model[6] = i64::MAX;
    for l in 0..=n {
        for r in l..=n {
            let expected: i64 = model[l..r].iter().fold(0i64, |a, &x| a.wrapping_add(x));
            assert_eq!(owned::poly_segtree_i64_query(&tree, l as u64, r as u64), expected);
        }
    }
}

#[test]
fn poly_eytz_lb_u64_executes() {
    assert_eq!(owned::poly_eytz_lb_u64(&[], 5), 0);
    assert_eq!(owned::poly_eytz_lb_u64(&[0], 5), 0);

    for sorted in [
        vec![42u64],
        vec![1, 3, 5, 7, 9, 11, 13],
        vec![0, 2, 2, 10, 20, 30, 100, 500, 1000, u64::MAX],
    ] {
        let eytz = build_eytzinger(&sorted);
        let probes = [0u64, 1, 2, 3, 4, 7, 13, 14, 42, 43, 50, 1000, u64::MAX - 1, u64::MAX];
        for &x in &probes {
            let pos = owned::poly_eytz_lb_u64(&eytz, x) as usize;
            let expected_idx = sorted.partition_point(|&v| v < x);
            if expected_idx == sorted.len() {
                assert_eq!(pos, 0, "u64 lb({x}) expected 0");
            } else {
                assert!(pos >= 1 && pos < eytz.len(), "u64 lb({x}) out of range: {pos}");
                assert_eq!(eytz[pos], sorted[expected_idx], "u64 lb({x}) wrong element");
            }
        }
    }
}

#[test]
fn poly_eytz_lb_u32_executes() {
    assert_eq!(owned::poly_eytz_lb_u32(&[], 5), 0);
    assert_eq!(owned::poly_eytz_lb_u32(&[0], 5), 0);

    for sorted in [
        vec![7u32],
        vec![0, 5, 10, 15, 20, 25, 30, 35, 40, 45],
        vec![1, 100, 1000, 100_000, u32::MAX - 1, u32::MAX],
    ] {
        let eytz = build_eytzinger(&sorted);
        let probes = [0u32, 1, 6, 7, 8, 15, 22, 45, 46, 100_000, u32::MAX - 1, u32::MAX];
        for &x in &probes {
            let pos = owned::poly_eytz_lb_u32(&eytz, x) as usize;
            let expected_idx = sorted.partition_point(|&v| v < x);
            if expected_idx == sorted.len() {
                assert_eq!(pos, 0, "u32 lb({x}) expected 0");
            } else {
                assert!(pos >= 1 && pos < eytz.len(), "u32 lb({x}) out of range: {pos}");
                assert_eq!(eytz[pos], sorted[expected_idx], "u32 lb({x}) wrong element");
            }
        }
    }
}

#[test]
fn poly_eytz_lb_i64_executes_with_signed_order() {
    assert_eq!(owned::poly_eytz_lb_i64(&[], -5), 0);
    assert_eq!(owned::poly_eytz_lb_i64(&[0], -5), 0);

    for sorted in [
        vec![-10i64],
        vec![-100, -50, -10, -1, 0, 5, 42],
        vec![i64::MIN, -1_000_000, -42, -1, 0, 1, 42, 1_000_000, i64::MAX],
    ] {
        let eytz = build_eytzinger(&sorted);
        let probes = [
            i64::MIN,
            i64::MIN + 1,
            -2_000_000,
            -100,
            -75,
            -50,
            -25,
            -10,
            -5,
            -1,
            0,
            1,
            5,
            10,
            42,
            100,
            i64::MAX - 1,
            i64::MAX,
        ];
        for &x in &probes {
            let pos = owned::poly_eytz_lb_i64(&eytz, x) as usize;
            let expected_idx = sorted.partition_point(|&v| v < x);
            if expected_idx == sorted.len() {
                assert_eq!(pos, 0, "i64 lb({x}) expected 0");
            } else {
                assert!(pos >= 1 && pos < eytz.len(), "i64 lb({x}) out of range: {pos}");
                assert_eq!(eytz[pos], sorted[expected_idx], "i64 lb({x}) wrong element");
            }
        }
    }
}
