//! Integration tests for the linked `owned fn` data-structure kernels:
//! - Eytzinger branchless sorted array (`eytzinger_lower_bound`, `eytzinger_has`)
//! - Briggs–Torczon SparseSet (`sparse_has`, `sparse_insert`, `sparse_remove`)
//! - 8-way SWAR SwissTable (`swiss_flat_get_or`, `swiss_flat_insert`, `swiss_flat_remove`)
//!
//! Each kernel's zero-axiom `EndToEnd` + `SpecTotal` certificate proves the
//! machine bytes match its Heather `owned fn` source on every well-typed input.
//! These tests exercise the System V shim, linker, and differential behavior
//! against Rust standard-library references across edge cases and randomized
//! operation streams.
#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use std::collections::{HashMap, HashSet};

use heather_linked::owned;

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 11
    }

    fn below(&mut self, n: u64) -> u64 {
        if n == 0 { 0 } else { self.next() % n }
    }
}

fn eytz_fill(sorted: &[u64], eytz: &mut [u64], k: usize, cursor: &mut usize) {
    if k < eytz.len() {
        eytz_fill(sorted, eytz, 2 * k, cursor);
        eytz[k] = sorted[*cursor];
        *cursor += 1;
        eytz_fill(sorted, eytz, 2 * k + 1, cursor);
    }
}

fn build_eytz(sorted: &[u64]) -> Vec<u64> {
    let mut eytz = vec![0u64; sorted.len() + 1];
    let mut cursor = 0usize;
    eytz_fill(sorted, &mut eytz, 1, &mut cursor);
    eytz
}

#[test]
fn eytzinger_edge_cases_and_exact_layout() {
    // Empty and 1-word (sentinel-only) slices.
    assert_eq!(owned::eytzinger_lower_bound(&[], 0), 0);
    assert_eq!(owned::eytzinger_lower_bound(&[0], 0), 0);
    assert_eq!(owned::eytzinger_has(&[], 0), 0);
    assert_eq!(owned::eytzinger_has(&[0], 0), 0);

    // 7-element complete tree matches `eytzinger_tests.hthr`.
    let sorted = [10u64, 20, 30, 40, 50, 60, 70];
    let eytz = build_eytz(&sorted);
    assert_eq!(eytz, [0, 40, 20, 60, 10, 30, 50, 70]);
    for &x in &[0u64, 10, 15, 20, 35, 40, 65, 70, 71, u64::MAX] {
        let pos = owned::eytzinger_lower_bound(&eytz, x) as usize;
        let expected_idx = sorted.partition_point(|&v| v < x);
        if expected_idx == sorted.len() {
            assert_eq!(pos, 0, "x={x}");
        } else {
            assert!(pos >= 1 && pos < eytz.len(), "x={x}, pos={pos}");
            assert_eq!(eytz[pos], sorted[expected_idx], "x={x}");
        }
        let expected_has = u64::from(sorted.binary_search(&x).is_ok());
        assert_eq!(owned::eytzinger_has(&eytz, x), expected_has, "has x={x}");
    }
}

#[test]
fn eytzinger_matches_partition_point_randomized() {
    let mut rng = Rng(0xe772_196e);
    for n in [1usize, 2, 3, 4, 5, 6, 7, 8, 15, 16, 31, 63, 100, 513] {
        let mut sorted: Vec<u64> = (0..n)
            .map(|_| match rng.below(12) {
                0 => 0,
                1 => u64::MAX,
                2 => rng.below(5), // duplicates
                _ => rng.next(),
            })
            .collect();
        sorted.sort_unstable();
        let eytz = build_eytz(&sorted);
        for _ in 0..200 {
            let x = match rng.below(6) {
                0 => 0,
                1 => u64::MAX,
                2 => sorted[rng.below(n as u64) as usize],
                3 => sorted[rng.below(n as u64) as usize].saturating_sub(1),
                4 => sorted[rng.below(n as u64) as usize].saturating_add(1),
                _ => rng.next(),
            };
            let pos = owned::eytzinger_lower_bound(&eytz, x) as usize;
            let idx = sorted.partition_point(|&v| v < x);
            if idx == n {
                assert_eq!(pos, 0, "n={n} x={x}");
            } else {
                assert!(pos >= 1 && pos <= n, "n={n} x={x} pos={pos}");
                assert_eq!(eytz[pos], sorted[idx], "n={n} x={x}");
            }
            let has = owned::eytzinger_has(&eytz, x);
            assert_eq!(has, u64::from(sorted.binary_search(&x).is_ok()), "n={n} x={x}");
        }
    }
}

#[test]
fn sparse_set_matches_hash_set_over_garbage_buffers() {
    // Empty buffers do not trap.
    assert_eq!(owned::sparse_has(&[], &[], 0, 0), 0);
    assert_eq!(owned::sparse_insert(&mut [], &mut [], 0, 0), 0);
    assert_eq!(owned::sparse_remove(&mut [], &mut [], 0, 0), 0);

    let mut rng = Rng(0x59a2_5e57);
    let cap = 256usize;
    let mut dense: Vec<u64> = (0..cap).map(|_| rng.next()).collect();
    let mut sparse: Vec<u64> = (0..cap).map(|_| rng.next()).collect();
    let mut n = 0u64;
    let mut model = HashSet::<u64>::new();

    for step in 0..10_000 {
        if step % 2000 == 1999 {
            // O(1) clear: reset `n` without touching `dense`/`sparse`.
            n = 0;
            model.clear();
        }
        // Include occasional out-of-range keys to verify bounds safety.
        let x = if rng.below(20) == 0 { cap as u64 + rng.below(5) } else { rng.below(cap as u64) };
        match rng.below(3) {
            0 => {
                let got = owned::sparse_has(&dense, &sparse, n, x);
                assert_eq!(got, u64::from(model.contains(&x)), "has x={x}");
            }
            1 => {
                n = owned::sparse_insert(&mut dense, &mut sparse, n, x);
                if (x as usize) < cap {
                    model.insert(x);
                }
                assert_eq!(n as usize, model.len(), "insert x={x}");
            }
            _ => {
                n = owned::sparse_remove(&mut dense, &mut sparse, n, x);
                model.remove(&x);
                assert_eq!(n as usize, model.len(), "remove x={x}");
            }
        }
    }
    for x in 0..cap as u64 {
        assert_eq!(owned::sparse_has(&dense, &sparse, n, x), u64::from(model.contains(&x)));
    }
}

#[test]
fn swiss_table_matches_hash_map_randomized() {
    // Empty buffers do not trap.
    assert_eq!(owned::swiss_flat_get_or(&[], &[], 42, 999), 999);
    assert_eq!(owned::swiss_flat_insert(&mut [], &mut [], 0, 42, 1), 3);
    assert_eq!(owned::swiss_flat_remove(&mut [], &[], 42), 0);

    let ng = 32usize; // 256 slots
    let cap = (ng * 8) as u64;
    let mut ctrl = vec![0x8080_8080_8080_8080u64; ng];
    let mut kv = vec![0u64; ng * 16];
    let mut empties = cap;
    let mut model = HashMap::<u64, u64>::new();
    let mut rng = Rng(0x5377_1550);

    // Bounded pool of 160 distinct keys (max occupancy < 65%, exercises tombstone reuse
    // and tombstone-avoiding delete across 15,000 randomized operations).
    let pool: Vec<u64> = (0..160)
        .map(|i| match i {
            0 => 0,
            1 => u64::MAX,
            2 => 0x8000_0000_0000_0000,
            _ => (i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0xcafe_babe,
        })
        .collect();

    for step in 0..15_000u64 {
        let k = pool[rng.below(pool.len() as u64) as usize];
        match rng.below(3) {
            0 => {
                let fallback = 0xdead_beef_0000_0000 ^ step;
                let got = owned::swiss_flat_get_or(&ctrl, &kv, k, fallback);
                let expected = model.get(&k).copied().unwrap_or(fallback);
                assert_eq!(got, expected, "step={step} get k={k:#x}");
            }
            1 => {
                let v = step.wrapping_mul(17).wrapping_add(1);
                let code = owned::swiss_flat_insert(&mut ctrl, &mut kv, empties, k, v);
                if code == 2 {
                    empties -= 1;
                }
                if code != 3 {
                    let was_present = model.insert(k, v).is_some();
                    if was_present {
                        assert_eq!(code, 0, "step={step} expected update code");
                    } else {
                        assert!(code == 1 || code == 2, "step={step} expected insert code, got {code}");
                    }
                } else {
                    // Only possible if empties dropped to 1 and no tombstone was on the chain.
                    assert!(empties <= 1, "step={step} unexpected refusal with empties={empties}");
                }
            }
            _ => {
                let code = owned::swiss_flat_remove(&mut ctrl, &kv, k);
                if code == 2 {
                    empties += 1;
                }
                let existed = model.remove(&k).is_some();
                if existed {
                    assert!(code == 1 || code == 2, "step={step} expected remove code, got {code}");
                } else {
                    assert_eq!(code, 0, "step={step} expected absent code");
                }
            }
        }
    }

    for &k in &pool {
        let got = owned::swiss_flat_get_or(&ctrl, &kv, k, 0);
        let expected = model.get(&k).copied().unwrap_or(0);
        assert_eq!(got, expected, "final check k={k:#x}");
    }
}
