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

use std::collections::{BTreeSet, HashMap, HashSet};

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

#[test]
fn fenwick_matches_reference_randomized() {
    // Edge cases: empty / sentinel-only buffers never trap.
    assert_eq!(owned::fenwick_add(&mut [], 1, 5), 0);
    assert_eq!(owned::fenwick_add(&mut [0], 1, 5), 0);
    assert_eq!(owned::fenwick_prefix_sum(&[], 5), 0);
    assert_eq!(owned::fenwick_lower_bound(&[], 0), 0);
    assert_eq!(owned::fenwick_lower_bound(&[], 1), 0);
    assert_eq!(owned::fenwick_lower_bound(&[0], 1), 1);

    let mut rng = Rng(0xfe9a_1c47);
    for n in [1usize, 7, 8, 64, 255, 256] {
        let mut bit = vec![0u64; n + 1];
        let mut arr = vec![0u64; n + 1];
        for _ in 0..2000 {
            match rng.below(3) {
                0 => {
                    let idx = rng.below((n + 2) as u64); // includes 0 and n + 1 OOB
                    let delta = rng.below(50);
                    let ret = owned::fenwick_add(&mut bit, idx, delta);
                    if idx >= 1 && (idx as usize) <= n {
                        assert_eq!(ret, 1);
                        arr[idx as usize] += delta;
                    } else {
                        assert_eq!(ret, 0);
                    }
                }
                1 => {
                    let idx = rng.below((n + 3) as u64);
                    let got = owned::fenwick_prefix_sum(&bit, idx);
                    let hi = (idx as usize).min(n);
                    let expected: u64 = arr[1..=hi].iter().sum();
                    assert_eq!(got, expected, "n={n} prefix_sum idx={idx}");
                }
                _ => {
                    let total: u64 = arr[1..=n].iter().sum();
                    let target = match rng.below(5) {
                        0 => 0,
                        1 => total,
                        2 => total + 1,
                        _ => rng.below(total + 5),
                    };
                    let got = owned::fenwick_lower_bound(&bit, target);
                    let mut expected = (n + 1) as u64;
                    if target == 0 {
                        expected = 0;
                    } else {
                        let mut acc = 0u64;
                        for k in 1..=n {
                            acc += arr[k];
                            if acc >= target {
                                expected = k as u64;
                                break;
                            }
                        }
                    }
                    assert_eq!(got, expected, "n={n} lower_bound target={target}");
                }
            }
        }
    }
}

#[test]
fn bittree_matches_btreeset_randomized() {
    // Short buffers and out-of-range keys never trap.
    assert_eq!(owned::bittree_insert(&mut [], 0), 0);
    assert_eq!(owned::bittree_remove(&mut [], 0), 0);
    assert_eq!(owned::bittree_next_ge(&[], 0), 4096);
    assert_eq!(owned::bittree_prev_le(&[], 0), 4096);

    let mut buf = vec![0u64; 65];
    let mut model = BTreeSet::<u64>::new();
    let mut rng = Rng(0xb177_2ee5);

    for step in 0..20_000u64 {
        let x = match rng.below(12) {
            0 => 0,
            1 => 63,
            2 => 64,
            3 => 4095,
            4 => 4096,
            5 => 9999,
            _ => rng.below(4096),
        };
        match rng.below(4) {
            0 => {
                let got = owned::bittree_insert(&mut buf, x);
                let expected = if x < 4096 { u64::from(model.insert(x)) } else { 0 };
                assert_eq!(got, expected, "step={step} insert x={x}");
            }
            1 => {
                let got = owned::bittree_remove(&mut buf, x);
                let expected = if x < 4096 { u64::from(model.remove(&x)) } else { 0 };
                assert_eq!(got, expected, "step={step} remove x={x}");
            }
            2 => {
                let got = owned::bittree_next_ge(&buf, x);
                let expected = if x < 4096 {
                    model.range(x..).next().copied().unwrap_or(4096)
                } else {
                    4096
                };
                assert_eq!(got, expected, "step={step} next_ge x={x}");
            }
            _ => {
                let got = owned::bittree_prev_le(&buf, x);
                let expected = model.range(..=x.min(4095)).next_back().copied().unwrap_or(4096);
                assert_eq!(got, expected, "step={step} prev_le x={x}");
            }
        }
    }
}

#[test]
fn robin_hood_matches_hash_map_randomized() {
    assert_eq!(owned::rh_get_or(&[], &[], 42, 999), 999);
    assert_eq!(owned::rh_insert(&mut [], &mut [], 0, 42, 1), 0);
    assert_eq!(owned::rh_remove(&mut [], &mut [], 0, 42), 0);

    let mut rng = Rng(0x20b1_900d);
    for cap in [1usize, 8, 64, 256] {
        let mut meta = vec![0u64; cap];
        let mut kv = vec![0u64; cap * 2];
        let mut size = 0u64;
        let mut model = HashMap::<u64, u64>::new();
        let pool_len = (cap * 3 / 2).max(2);
        let pool: Vec<u64> = (0..pool_len)
            .map(|i| (i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x55aa_1234)
            .collect();

        for step in 0..8_000u64 {
            let k = pool[rng.below(pool.len() as u64) as usize];
            match rng.below(3) {
                0 => {
                    let fb = 0xdead_0000 ^ step;
                    let got = owned::rh_get_or(&meta, &kv, k, fb);
                    let expected = model.get(&k).copied().unwrap_or(fb);
                    assert_eq!(got, expected, "cap={cap} step={step} get k={k:#x}");
                }
                1 => {
                    let v = step.wrapping_mul(31).wrapping_add(7);
                    let next_size = owned::rh_insert(&mut meta, &mut kv, size, k, v);
                    if model.contains_key(&k) {
                        model.insert(k, v);
                        assert_eq!(next_size, size, "cap={cap} step={step} overwrite size");
                    } else if (size as usize) < cap {
                        model.insert(k, v);
                        assert_eq!(next_size, size + 1, "cap={cap} step={step} insert size");
                    } else {
                        assert_eq!(next_size, size, "cap={cap} step={step} full size");
                    }
                    size = next_size;
                    assert_eq!(size as usize, model.len());
                }
                _ => {
                    let next_size = owned::rh_remove(&mut meta, &mut kv, size, k);
                    let existed = model.remove(&k).is_some();
                    assert_eq!(next_size, if existed { size - 1 } else { size }, "cap={cap} step={step} remove");
                    size = next_size;
                    assert_eq!(size as usize, model.len());
                }
            }
        }
    }
}

#[test]
fn indexed_heap_matches_reference_randomized() {
    assert_eq!(owned::iheap_insert(&mut [], 4, 0, 0, 10), 0);
    assert_eq!(owned::iheap_decrease_key(&mut [], 4, 0, 0, 5), 0);
    assert_eq!(owned::iheap_pop_min(&mut [], 4, 0), 0);

    let mut rng = Rng(0x14ea_9001);
    let cap = 128usize;
    let mut buf = vec![0u64; cap * 3];
    for p in &mut buf[2 * cap..3 * cap] {
        *p = cap as u64;
    }
    let mut size = 0u64;
    let mut model = HashMap::<u64, u64>::new();

    for step in 0..15_000u64 {
        if step % 3000 == 2999 {
            // O(1) clear: reset `size = 0` with stale `pos`!
            size = 0;
            model.clear();
        }
        match rng.below(3) {
            0 => {
                let k = rng.below(cap as u64);
                let prio = rng.below(10_000);
                let next_size = owned::iheap_insert(&mut buf, cap as u64, size, k, prio);
                if !model.contains_key(&k) {
                    model.insert(k, prio);
                    assert_eq!(next_size, size + 1, "step={step} insert fresh k={k}");
                } else {
                    assert_eq!(next_size, size, "step={step} insert dup k={k}");
                }
                size = next_size;
            }
            1 => {
                let k = rng.below(cap as u64);
                let new_prio = rng.below(10_000);
                let changed = owned::iheap_decrease_key(&mut buf, cap as u64, size, k, new_prio);
                let expected = match model.get(&k).copied() {
                    Some(old) if new_prio < old => {
                        model.insert(k, new_prio);
                        1
                    }
                    _ => 0,
                };
                assert_eq!(changed, expected, "step={step} decrease k={k}");
            }
            _ => {
                if size == 0 {
                    assert!(model.is_empty());
                    assert_eq!(owned::iheap_pop_min(&mut buf, cap as u64, 0), 0);
                } else {
                    let min_key = buf[0];
                    let min_prio = buf[cap];
                    let expected_min_prio = *model.values().min().unwrap();
                    assert_eq!(min_prio, expected_min_prio, "step={step} min_prio");
                    assert_eq!(model.get(&min_key).copied(), Some(min_prio), "step={step} min_key");
                    model.remove(&min_key);
                    size = owned::iheap_pop_min(&mut buf, cap as u64, size);
                    assert_eq!(size as usize, model.len(), "step={step} pop size");
                }
            }
        }
    }
}

#[test]
fn segtree_sum_and_min_match_reference_randomized() {
    assert_eq!(owned::segtree_sum_set(&mut [], 0, 10), 0);
    assert_eq!(owned::segtree_sum_query(&[], 0, 1), 0);
    assert_eq!(owned::segtree_min_set(&mut [], 0, 10), 0);
    assert_eq!(owned::segtree_min_query(&[], 0, 1), u64::MAX);

    let mut rng = Rng(0x5e97_2ee5);
    for n in [1usize, 2, 3, 7, 8, 13, 64, 129] {
        let mut sum_tree = vec![0u64; 2 * n];
        let mut min_tree = vec![u64::MAX; 2 * n];
        let mut arr = vec![0u64; n];
        // Initialize all leaves via native set so both trees are valid.
        for i in 0..n {
            let v = rng.below(10_000);
            arr[i] = v;
            assert_eq!(owned::segtree_sum_set(&mut sum_tree, i as u64, v), 1);
            assert_eq!(owned::segtree_min_set(&mut min_tree, i as u64, v), 1);
        }
        for _ in 0..1000 {
            if rng.below(3) == 0 {
                let idx = rng.below((n + 2) as u64); // includes OOB
                let val = rng.below(10_000);
                let rs = owned::segtree_sum_set(&mut sum_tree, idx, val);
                let rm = owned::segtree_min_set(&mut min_tree, idx, val);
                if (idx as usize) < n {
                    assert_eq!(rs, 1);
                    assert_eq!(rm, 1);
                    arr[idx as usize] = val;
                } else {
                    assert_eq!(rs, 0);
                    assert_eq!(rm, 0);
                }
            } else {
                let l = rng.below((n + 3) as u64);
                let r = rng.below((n + 3) as u64);
                let got_sum = owned::segtree_sum_query(&sum_tree, l, r);
                let got_min = owned::segtree_min_query(&min_tree, l, r);
                let lo = (l as usize).min(n);
                let hi = (r as usize).min(n);
                let expected_sum: u64 = if lo < hi { arr[lo..hi].iter().sum() } else { 0 };
                let expected_min: u64 = if lo < hi { *arr[lo..hi].iter().min().unwrap() } else { u64::MAX };
                assert_eq!(got_sum, expected_sum, "n={n} sum [{l}, {r})");
                assert_eq!(got_min, expected_min, "n={n} min [{l}, {r})");
            }
        }
    }
}

fn stree_fill(padded: &[u64], buf: &mut [u64], num_nodes: usize, node: usize, cursor: &mut usize) {
    if node < num_nodes {
        for j in 0..8 {
            stree_fill(padded, buf, num_nodes, node * 9 + j + 1, cursor);
            buf[node * 8 + j] = padded[*cursor];
            *cursor += 1;
        }
        stree_fill(padded, buf, num_nodes, node * 9 + 9, cursor);
    }
}

fn build_stree(sorted: &[u64]) -> Vec<u64> {
    let num_nodes = (sorted.len() + 7) / 8;
    let total = num_nodes * 8;
    let mut padded = vec![u64::MAX; total];
    padded[..sorted.len()].copy_from_slice(sorted);
    let mut buf = vec![0u64; total];
    let mut cursor = 0usize;
    stree_fill(&padded, &mut buf, num_nodes, 0, &mut cursor);
    assert_eq!(cursor, total);
    buf
}

#[test]
fn static_btree_matches_partition_point_randomized() {
    assert_eq!(owned::stree_lower_bound(&[], 42), 0);
    assert_eq!(owned::stree_has(&[], 42), 0);

    let mut rng = Rng(0x572e_eb08);
    for n in [1usize, 7, 8, 9, 16, 72, 80, 256, 513] {
        let mut sorted: Vec<u64> = (0..n)
            .map(|_| match rng.below(10) {
                0 => 0,
                1 => rng.below(5),
                _ => rng.next() & 0x00ff_ffff_ffff_fffe,
            })
            .collect();
        sorted.sort_unstable();
        let buf = build_stree(&sorted);
        let cap = buf.len();
        for _ in 0..250 {
            let x = match rng.below(6) {
                0 => 0,
                1 => u64::MAX - 1,
                2 => sorted[rng.below(n as u64) as usize],
                3 => sorted[rng.below(n as u64) as usize].saturating_sub(1),
                4 => sorted[rng.below(n as u64) as usize].saturating_add(1),
                _ => rng.next() & 0x00ff_ffff_ffff_fffe,
            };
            let pos = owned::stree_lower_bound(&buf, x) as usize;
            let idx = sorted.partition_point(|&v| v < x);
            if idx == n {
                assert!(pos == cap || buf[pos] == u64::MAX, "n={n} x={x} pos={pos}");
            } else {
                assert!(pos < cap, "n={n} x={x} pos={pos}");
                assert_eq!(buf[pos], sorted[idx], "n={n} x={x}");
            }
            let has = owned::stree_has(&buf, x);
            assert_eq!(has, u64::from(sorted.binary_search(&x).is_ok()), "has n={n} x={x}");
        }
    }
}
