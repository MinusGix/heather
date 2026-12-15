//! Live x86-64 execution tests for polymorphic typeclass-driven `owned fn`
//! kernels compiled and linked from `lib/native/data/poly_data_native.hthr`
//! and `lib/native/data/poly_containers_native.hthr`:
//! - Generic `Monoid<T>(op)` segment tree (`segtree_poly_{set,query}`):
//!   * `poly_segtree_sum_{set,query}` (`&mut [u64]` / `&[u64]`, wrapping sum)
//!   * `poly_segtree_min_{set,query}` (`&mut [u64]` / `&[u64]`, unsigned min)
//!   * `poly_segtree_i64_{set,query}` (`&mut [i64]` / `&[i64]`, signed sum)
//! - Generic `Cmp<T> + Default<T>` Eytzinger lower bound (`eytzinger_poly_lower_bound`):
//!   * `poly_eytz_lb_u64` (`&[u64], u64 -> u64`)
//!   * `poly_eytz_lb_u32` (`&[u32], u32 -> u64`)
//!   * `poly_eytz_lb_i64` (`&[i64], i64 -> u64`, signed two's-complement order)
//! - Generic polymorphic `record` containers & `PackedRepr` instantiations:
//!   * `poly_slot_read_u8_u64` (`&PolyPairSlot<u8, u64>`, packed 9-byte struct)
//!   * `poly_slot_add_i64` (`&mut PolyPairSlot<u64, SInt(64)>`, typed `{u64, i64}`)
//!   * `poly_ring_push_u64` / `poly_ring_push_i64` (`&mut PolyRingCursor`, `&mut [u64]` / `&mut [i64]`)
//!   * `poly_opt_first_nz64` (`&[u64], Option<NonZeroU64> -> Option<u64>`, niche-packed `PackedRepr`)
//!   * `ring_buf_{get,push}_{u64,i64}` + zero-cost `_view` SoA wrappers
//! - Polymorphic single-object SoA containers (`lib/native/data/poly_soa_containers_native.hthr`):
//!   * `PolyRobinHood<K, V>`: `poly_rh_{get,insert,remove}_{u64_i64,i64_u64}` + `_view` wrappers
//!   * `PolySlotMap<T>`: `poly_slotmap_{get,insert,remove}_{u64,i64}` + `_view` wrappers
//!   * `PolyIHeap<K>`: `poly_iheap_{insert,decrease_key,pop_min}_{u64,i64}` + `_view` wrappers
#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use core::num::NonZeroU64;

use heather_linked::owned::{
    self, poly_iheap_decrease_key_i64_h, poly_iheap_decrease_key_u64_h, poly_iheap_insert_i64_h,
    poly_iheap_insert_u64_h, poly_iheap_pop_min_i64_h, poly_iheap_pop_min_u64_h,
    poly_rh_get_i64_u64_t, poly_rh_get_u64_i64_t, poly_rh_insert_i64_u64_t,
    poly_rh_insert_u64_i64_t, poly_rh_remove_i64_u64_t, poly_rh_remove_u64_i64_t,
    poly_ring_push_i64_cur, poly_ring_push_u64_cur, poly_slot_add_i64_s, poly_slot_read_u8_u64_s,
    poly_slotmap_get_i64_sm, poly_slotmap_get_u64_sm, poly_slotmap_insert_i64_sm,
    poly_slotmap_insert_u64_sm, poly_slotmap_remove_i64_sm, poly_slotmap_remove_u64_sm,
    ring_buf_get_i64_rb, ring_buf_get_u64_rb, ring_buf_push_i64_rb, ring_buf_push_u64_rb,
};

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

#[test]
fn poly_slot_packed_u8_u64_read_executes() {
    assert_eq!(core::mem::size_of::<poly_slot_read_u8_u64_s>(), 9);
    assert_eq!(core::mem::align_of::<poly_slot_read_u8_u64_s>(), 1);

    let s1 = poly_slot_read_u8_u64_s { f0: 7, f1: 1_000_000_000_000 };
    assert_eq!(owned::poly_slot_read_u8_u64(&s1), 1_000_000_000_007);

    let s2 = poly_slot_read_u8_u64_s { f0: 0xff, f1: u64::MAX - 5 };
    assert_eq!(owned::poly_slot_read_u8_u64(&s2), 0xffu64.wrapping_add(u64::MAX - 5));
}

#[test]
fn poly_slot_mut_i64_add_executes() {
    assert_eq!(core::mem::size_of::<poly_slot_add_i64_s>(), 16);
    assert_eq!(core::mem::align_of::<poly_slot_add_i64_s>(), 8);

    let mut s = poly_slot_add_i64_s { f0: 42, f1: -10 };
    assert_eq!(owned::poly_slot_add_i64(&mut s, -5), -15);
    assert_eq!(s, poly_slot_add_i64_s { f0: 42, f1: -15 });

    assert_eq!(owned::poly_slot_add_i64(&mut s, 25), 10);
    assert_eq!(s, poly_slot_add_i64_s { f0: 42, f1: 10 });

    // Wrapping boundary check, key field untouched.
    let mut edge = poly_slot_add_i64_s { f0: 0xdead_beef, f1: i64::MAX };
    assert_eq!(owned::poly_slot_add_i64(&mut edge, 1), i64::MIN);
    assert_eq!(edge, poly_slot_add_i64_s { f0: 0xdead_beef, f1: i64::MIN });
}

#[test]
fn poly_ring_push_u64_and_i64_execute() {
    assert_eq!(core::mem::size_of::<poly_ring_push_u64_cur>(), 24);
    assert_eq!(core::mem::size_of::<poly_ring_push_i64_cur>(), 24);

    // u64 instantiation wrapping around head = 2.
    let mut cur_u = poly_ring_push_u64_cur { f0: 2, f1: 0, f2: 4 };
    let mut buf_u = [0u64; 4];
    assert_eq!(owned::poly_ring_push_u64(&mut cur_u, &mut buf_u, 11), 1);
    assert_eq!(owned::poly_ring_push_u64(&mut cur_u, &mut buf_u, 22), 1);
    assert_eq!(owned::poly_ring_push_u64(&mut cur_u, &mut buf_u, 33), 1);
    assert_eq!(owned::poly_ring_push_u64(&mut cur_u, &mut buf_u, 44), 1);
    assert_eq!(cur_u, poly_ring_push_u64_cur { f0: 2, f1: 4, f2: 4 });
    assert_eq!(buf_u, [33, 44, 11, 22]);
    // Full ring refuses push.
    assert_eq!(owned::poly_ring_push_u64(&mut cur_u, &mut buf_u, 55), 0);
    assert_eq!(buf_u, [33, 44, 11, 22]);

    // i64 instantiation with negative values wrapping around head = 3.
    let mut cur_i = poly_ring_push_i64_cur { f0: 3, f1: 0, f2: 4 };
    let mut buf_i = [0i64; 4];
    assert_eq!(owned::poly_ring_push_i64(&mut cur_i, &mut buf_i, -100), 1);
    assert_eq!(owned::poly_ring_push_i64(&mut cur_i, &mut buf_i, i64::MIN), 1);
    assert_eq!(owned::poly_ring_push_i64(&mut cur_i, &mut buf_i, 77), 1);
    assert_eq!(cur_i, poly_ring_push_i64_cur { f0: 3, f1: 3, f2: 4 });
    assert_eq!(buf_i, [i64::MIN, 77, 0, -100]);

    // Invalid (non-pow2 or zero) capacity rejected safely.
    let mut bad = poly_ring_push_i64_cur { f0: 0, f1: 0, f2: 3 };
    assert_eq!(owned::poly_ring_push_i64(&mut bad, &mut buf_i, -1), 0);
}

#[test]
fn poly_opt_first_nz64_packed_repr_executes() {
    let fb = NonZeroU64::new(999);
    assert_eq!(owned::poly_opt_first_nz64(&[], None), None);
    assert_eq!(owned::poly_opt_first_nz64(&[], fb), Some(999));
    assert_eq!(owned::poly_opt_first_nz64(&[0, 0, 0], None), None);
    assert_eq!(owned::poly_opt_first_nz64(&[0, 0, 0], fb), Some(999));
    assert_eq!(owned::poly_opt_first_nz64(&[0, 0, 42, 99], None), Some(42));
    assert_eq!(owned::poly_opt_first_nz64(&[7, 0, 42], fb), Some(7));
    assert_eq!(owned::poly_opt_first_nz64(&[0, u64::MAX, 1], None), Some(u64::MAX));
}

#[test]
fn ring_buf_soa_u64_and_i64_execute() {
    // u64 SoA-flattened RingBuf<u64> wrapping around head = 3, cap = 4.
    let (mut head, mut len, mut cap) = (3u64, 0u64, 4u64);
    let mut buf = [0u64; 4];
    assert_eq!(owned::ring_buf_push_u64(&mut head, &mut len, &mut cap, &mut buf, 10), 1);
    assert_eq!(owned::ring_buf_push_u64(&mut head, &mut len, &mut cap, &mut buf, 20), 1);
    assert_eq!(owned::ring_buf_push_u64(&mut head, &mut len, &mut cap, &mut buf, 30), 1);
    assert_eq!(owned::ring_buf_push_u64(&mut head, &mut len, &mut cap, &mut buf, 40), 1);
    assert_eq!((head, len, cap), (3, 4, 4));
    assert_eq!(buf, [20, 30, 40, 10]);
    // Full ring refuses push.
    assert_eq!(owned::ring_buf_push_u64(&mut head, &mut len, &mut cap, &mut buf, 50), 0);
    // Indexed logical reads + OOB fallback.
    assert_eq!(owned::ring_buf_get_u64(head, len, cap, &buf, 0, 999), 10);
    assert_eq!(owned::ring_buf_get_u64(head, len, cap, &buf, 1, 999), 20);
    assert_eq!(owned::ring_buf_get_u64(head, len, cap, &buf, 2, 999), 30);
    assert_eq!(owned::ring_buf_get_u64(head, len, cap, &buf, 3, 999), 40);
    assert_eq!(owned::ring_buf_get_u64(head, len, cap, &buf, 4, 999), 999);

    // i64 SoA-flattened RingBuf<SInt(64)> with negative/boundary values.
    let (mut hi, mut li, mut ci) = (2u64, 0u64, 4u64);
    let mut bufi = [0i64; 4];
    assert_eq!(owned::ring_buf_push_i64(&mut hi, &mut li, &mut ci, &mut bufi, -100), 1);
    assert_eq!(owned::ring_buf_push_i64(&mut hi, &mut li, &mut ci, &mut bufi, i64::MIN), 1);
    assert_eq!(owned::ring_buf_push_i64(&mut hi, &mut li, &mut ci, &mut bufi, 77), 1);
    assert_eq!((hi, li, ci), (2, 3, 4));
    assert_eq!(bufi, [77, 0, -100, i64::MIN]);
    assert_eq!(owned::ring_buf_get_i64(hi, li, ci, &bufi, 0, -1), -100);
    assert_eq!(owned::ring_buf_get_i64(hi, li, ci, &bufi, 1, -1), i64::MIN);
    assert_eq!(owned::ring_buf_get_i64(hi, li, ci, &bufi, 2, -1), 77);
    assert_eq!(owned::ring_buf_get_i64(hi, li, ci, &bufi, 3, -1), -1);

    // Non-power-of-two capacity rejected safely.
    let (mut bh, mut bl, mut bc) = (0u64, 0u64, 3u64);
    assert_eq!(owned::ring_buf_push_i64(&mut bh, &mut bl, &mut bc, &mut bufi, -5), 0);
    assert_eq!(owned::ring_buf_get_i64(bh, bl, bc, &bufi, 0, -42), -42);

    // Zero-cost Rust SoA view structs (`ring_buf_{push,get}_{u64,i64}_view`).
    let mut vbuf_u = [0u64; 4];
    let mut rb_u = ring_buf_push_u64_rb { head: 1, len: 0, cap: 4, buf: &mut vbuf_u };
    assert_eq!(owned::ring_buf_push_u64_view(&mut rb_u, 101), 1);
    assert_eq!(owned::ring_buf_push_u64_view(&mut rb_u, 202), 1);
    assert_eq!((rb_u.head, rb_u.len, rb_u.cap), (1, 2, 4));
    let rview_u = ring_buf_get_u64_rb { head: rb_u.head, len: rb_u.len, cap: rb_u.cap, buf: rb_u.buf };
    assert_eq!(owned::ring_buf_get_u64_view(&rview_u, 0, 0), 101);
    assert_eq!(owned::ring_buf_get_u64_view(&rview_u, 1, 0), 202);
    assert_eq!(owned::ring_buf_get_u64_view(&rview_u, 2, 777), 777);

    let mut vbuf_i = [0i64; 4];
    let mut rb_i = ring_buf_push_i64_rb { head: 3, len: 0, cap: 4, buf: &mut vbuf_i };
    assert_eq!(owned::ring_buf_push_i64_view(&mut rb_i, -50), 1);
    assert_eq!(owned::ring_buf_push_i64_view(&mut rb_i, i64::MAX), 1);
    assert_eq!((rb_i.head, rb_i.len, rb_i.cap), (3, 2, 4));
    let rview_i = ring_buf_get_i64_rb { head: rb_i.head, len: rb_i.len, cap: rb_i.cap, buf: rb_i.buf };
    assert_eq!(owned::ring_buf_get_i64_view(&rview_i, 0, -1), -50);
    assert_eq!(owned::ring_buf_get_i64_view(&rview_i, 1, -1), i64::MAX);
    assert_eq!(owned::ring_buf_get_i64_view(&rview_i, 2, -9), -9);
}

#[test]
fn poly_robin_hood_u64_i64_and_i64_u64_execute() {
    // Empty / invalid guards.
    assert_eq!(owned::poly_rh_get_u64_i64(&[], &[], &[], 1, -99), -99);
    assert_eq!(owned::poly_rh_insert_u64_i64(&mut [], &mut [], &mut [], 1, -5), 0);
    assert_eq!(owned::poly_rh_remove_u64_i64(&mut [], &mut [], &mut [], 1), 0);

    // 1. u64 -> i64 map (cap = 8, dists.len() = 9 with dists[8] = size).
    let cap = 8usize;
    let mut dists = vec![0u64; cap + 1];
    let mut keys = vec![0u64; cap];
    let mut vals = vec![0i64; cap];
    let pairs: [(u64, i64); 8] = [
        (0, i64::MIN),
        (1, -1),
        (42, -4200),
        (100, 0),
        (999, 12345),
        (0xdead_beef, -777),
        (u64::MAX - 1, i64::MAX),
        (u64::MAX, -999_999),
    ];

    for &(k, v) in &pairs {
        let mut t = poly_rh_insert_u64_i64_t { dists: &mut dists, keys: &mut keys, vals: &mut vals };
        assert_eq!(owned::poly_rh_insert_u64_i64_view(&mut t, k, v), 1);
    }
    assert_eq!(dists[cap], 8);

    // Table is now 100% full: new key rejected, existing key updates in place!
    {
        let mut t = poly_rh_insert_u64_i64_t { dists: &mut dists, keys: &mut keys, vals: &mut vals };
        assert_eq!(owned::poly_rh_insert_u64_i64_view(&mut t, 7777, 1), 0);
        assert_eq!(owned::poly_rh_insert_u64_i64_view(&mut t, 42, -4242), 2);
    }
    assert_eq!(dists[cap], 8);

    for &(k, v) in &pairs {
        let expected = if k == 42 { -4242 } else { v };
        let t = poly_rh_get_u64_i64_t { dists: &dists, keys: &keys, vals: &vals };
        assert_eq!(owned::poly_rh_get_u64_i64_view(&t, k, 555), expected, "get({k})");
    }
    assert_eq!(owned::poly_rh_get_u64_i64(&dists, &keys, &vals, 7777, 555), 555);

    // Tombstone-free backward-shift removals preserve every remaining key.
    for &rm_k in &[42u64, 0, u64::MAX, 100] {
        let mut t = poly_rh_remove_u64_i64_t { dists: &mut dists, keys: &mut keys, vals: &mut vals };
        assert_eq!(owned::poly_rh_remove_u64_i64_view(&mut t, rm_k), 1);
        assert_eq!(owned::poly_rh_remove_u64_i64_view(&mut t, rm_k), 0);
    }
    assert_eq!(dists[cap], 4);
    for &(k, v) in &pairs {
        let t = poly_rh_get_u64_i64_t { dists: &dists, keys: &keys, vals: &vals };
        if matches!(k, 42 | 0 | u64::MAX | 100) {
            assert_eq!(owned::poly_rh_get_u64_i64_view(&t, k, -123), -123);
        } else {
            assert_eq!(owned::poly_rh_get_u64_i64_view(&t, k, -123), v);
        }
    }

    // Re-insert into freed slots.
    assert_eq!(owned::poly_rh_insert_u64_i64(&mut dists, &mut keys, &mut vals, 7777, -7777), 1);
    assert_eq!(dists[cap], 5);
    assert_eq!(owned::poly_rh_get_u64_i64(&dists, &keys, &vals, 7777, 0), -7777);

    // 2. i64 -> u64 map with negative and boundary signed keys.
    let mut dists2 = vec![0u64; cap + 1];
    let mut keys2 = vec![0i64; cap];
    let mut vals2 = vec![0u64; cap];
    let signed_pairs: [(i64, u64); 6] = [
        (i64::MIN, 11),
        (-1_000_000, 22),
        (-1, 33),
        (0, 44),
        (1, 55),
        (i64::MAX, 66),
    ];
    for &(k, v) in &signed_pairs {
        let mut t = poly_rh_insert_i64_u64_t { dists: &mut dists2, keys: &mut keys2, vals: &mut vals2 };
        assert_eq!(owned::poly_rh_insert_i64_u64_view(&mut t, k, v), 1);
    }
    for &(k, v) in &signed_pairs {
        let t = poly_rh_get_i64_u64_t { dists: &dists2, keys: &keys2, vals: &vals2 };
        assert_eq!(owned::poly_rh_get_i64_u64_view(&t, k, 999), v, "i64 get({k})");
    }
    {
        let mut t = poly_rh_remove_i64_u64_t { dists: &mut dists2, keys: &mut keys2, vals: &mut vals2 };
        assert_eq!(owned::poly_rh_remove_i64_u64_view(&mut t, -1), 1);
        assert_eq!(owned::poly_rh_remove_i64_u64_view(&mut t, i64::MIN), 1);
    }
    assert_eq!(dists2[cap], 4);
    assert_eq!(owned::poly_rh_get_i64_u64(&dists2, &keys2, &vals2, -1, 999), 999);
    assert_eq!(owned::poly_rh_get_i64_u64(&dists2, &keys2, &vals2, i64::MIN, 999), 999);
    assert_eq!(owned::poly_rh_get_i64_u64(&dists2, &keys2, &vals2, i64::MAX, 999), 66);
}

#[test]
fn poly_slotmap_u64_and_i64_execute_aba_safe() {
    // Empty guard.
    assert_eq!(owned::poly_slotmap_insert_u64(&mut 0xFFFF_FFFF, &mut 0, &mut [], &mut [], 1), u64::MAX);
    assert_eq!(owned::poly_slotmap_get_i64(0xFFFF_FFFF, 0, &[], &[], 0, -5), -5);

    // 1. i64 SlotMap via zero-cost SoA view structs.
    let mut ctrl = [0u64; 3];
    let mut vals = [0i64; 3];
    let mut cursor = 0xFFFF_FFFFu64;
    let mut len = 0u64;

    let h0 = {
        let mut sm = poly_slotmap_insert_i64_sm { cursor, len, ctrl: &mut ctrl, vals: &mut vals };
        let h = owned::poly_slotmap_insert_i64_view(&mut sm, -100);
        cursor = sm.cursor;
        len = sm.len;
        h
    };
    let h1 = {
        let mut sm = poly_slotmap_insert_i64_sm { cursor, len, ctrl: &mut ctrl, vals: &mut vals };
        let h = owned::poly_slotmap_insert_i64_view(&mut sm, i64::MIN);
        cursor = sm.cursor;
        len = sm.len;
        h
    };
    let h2 = {
        let mut sm = poly_slotmap_insert_i64_sm { cursor, len, ctrl: &mut ctrl, vals: &mut vals };
        let h = owned::poly_slotmap_insert_i64_view(&mut sm, i64::MAX);
        cursor = sm.cursor;
        len = sm.len;
        h
    };
    assert_eq!(len, 3);
    // Full table returns u64::MAX sentinel.
    assert_eq!(owned::poly_slotmap_insert_i64(&mut cursor, &mut len, &mut ctrl, &mut vals, 7), u64::MAX);

    {
        let sm = poly_slotmap_get_i64_sm { cursor, len, ctrl: &ctrl, vals: &vals };
        assert_eq!(owned::poly_slotmap_get_i64_view(&sm, h0, -1), -100);
        assert_eq!(owned::poly_slotmap_get_i64_view(&sm, h1, -1), i64::MIN);
        assert_eq!(owned::poly_slotmap_get_i64_view(&sm, h2, -1), i64::MAX);
    }

    // Remove middle slot `h1`, verify double-remove fails and slot is recycled with bumped generation!
    {
        let mut sm = poly_slotmap_remove_i64_sm { cursor, len, ctrl: &mut ctrl, vals: &mut vals };
        assert_eq!(owned::poly_slotmap_remove_i64_view(&mut sm, h1), 1);
        assert_eq!(owned::poly_slotmap_remove_i64_view(&mut sm, h1), 0);
        cursor = sm.cursor;
        len = sm.len;
    }
    assert_eq!(len, 2);
    assert_eq!(owned::poly_slotmap_get_i64(cursor, len, &ctrl, &vals, h1, -999), -999);

    // Re-insert reuses slot 1 at generation 1: new handle works, stale handle `h1` is ABA-rejected!
    let h1_new = owned::poly_slotmap_insert_i64(&mut cursor, &mut len, &mut ctrl, &mut vals, 42);
    assert_eq!(len, 3);
    assert_eq!(h1_new & 0xFFFF_FFFF, h1 & 0xFFFF_FFFF);
    assert_eq!(h1_new >> 32, (h1 >> 32) + 1);
    assert_eq!(owned::poly_slotmap_get_i64(cursor, len, &ctrl, &vals, h1, -999), -999);
    assert_eq!(owned::poly_slotmap_get_i64(cursor, len, &ctrl, &vals, h1_new, -999), 42);

    // 2. u64 SlotMap quick roundtrip via view wrappers.
    let mut ctrl_u = [0u64; 2];
    let mut vals_u = [0u64; 2];
    let mut sm_u = poly_slotmap_insert_u64_sm { cursor: 0xFFFF_FFFF, len: 0, ctrl: &mut ctrl_u, vals: &mut vals_u };
    let hu = owned::poly_slotmap_insert_u64_view(&mut sm_u, 0xcafe_babe);
    assert_eq!(sm_u.len, 1);
    let sm_u_rd = poly_slotmap_get_u64_sm { cursor: sm_u.cursor, len: sm_u.len, ctrl: sm_u.ctrl, vals: sm_u.vals };
    assert_eq!(owned::poly_slotmap_get_u64_view(&sm_u_rd, hu, 0), 0xcafe_babe);
    let mut sm_u_rm = poly_slotmap_remove_u64_sm { cursor: sm_u.cursor, len: sm_u.len, ctrl: sm_u.ctrl, vals: sm_u.vals };
    assert_eq!(owned::poly_slotmap_remove_u64_view(&mut sm_u_rm, hu), 1);
    assert_eq!(sm_u_rm.len, 0);
}

#[test]
fn poly_iheap_u64_and_signed_i64_execute() {
    // Empty guards.
    assert_eq!(owned::poly_iheap_pop_min_u64(&mut [], &mut [], &mut []), u64::MAX);
    assert_eq!(owned::poly_iheap_pop_min_i64(&mut [], &mut [], &mut []), u64::MAX);

    // 1. Signed SInt(64) addressable min-heap (verifies true signed ordering!).
    let cap = 8usize;
    let mut heap = vec![0u64; cap + 1];
    let mut pos = vec![cap as u64; cap];
    let mut keys = vec![0i64; cap];

    let entries: [(u64, i64); 7] = [
        (0, 50),
        (1, -10),
        (2, i64::MAX),
        (3, 0),
        (4, -500),
        (5, 100),
        (6, -1),
    ];
    for &(id, k) in &entries {
        let mut h = poly_iheap_insert_i64_h { heap: &mut heap, pos: &mut pos, keys: &mut keys };
        assert_eq!(owned::poly_iheap_insert_i64_view(&mut h, id, k), 1);
    }
    assert_eq!(heap[cap], 7);
    // Duplicate id rejected.
    assert_eq!(owned::poly_iheap_insert_i64(&mut heap, &mut pos, &mut keys, 4, -999), 0);

    // Decrease key of id=2 from i64::MAX down to i64::MIN, and id=5 from 100 down to -20!
    {
        let mut h = poly_iheap_decrease_key_i64_h { heap: &mut heap, pos: &mut pos, keys: &mut keys };
        assert_eq!(owned::poly_iheap_decrease_key_i64_view(&mut h, 2, i64::MIN), 1);
        assert_eq!(owned::poly_iheap_decrease_key_i64_view(&mut h, 5, -20), 1);
        // Increasing or equal priority is rejected.
        assert_eq!(owned::poly_iheap_decrease_key_i64_view(&mut h, 5, -20), 0);
        assert_eq!(owned::poly_iheap_decrease_key_i64_view(&mut h, 5, 0), 0);
        // Absent id rejected.
        assert_eq!(owned::poly_iheap_decrease_key_i64_view(&mut h, 7, -100), 0);
    }

    // Pop all 7 elements: must come out in exact signed ascending order!
    let expected_signed: [(u64, i64); 7] = [
        (2, i64::MIN),
        (4, -500),
        (5, -20),
        (1, -10),
        (6, -1),
        (3, 0),
        (0, 50),
    ];
    for &(exp_id, exp_key) in &expected_signed {
        assert_eq!(keys[0], exp_key, "min key mismatch before popping id {exp_id}");
        let mut h = poly_iheap_pop_min_i64_h { heap: &mut heap, pos: &mut pos, keys: &mut keys };
        let got = owned::poly_iheap_pop_min_i64_view(&mut h);
        assert_eq!(got, exp_id);
        assert_eq!(pos[exp_id as usize], cap as u64);
    }
    assert_eq!(heap[cap], 0);
    assert_eq!(owned::poly_iheap_pop_min_i64(&mut heap, &mut pos, &mut keys), u64::MAX);

    // Re-insert popped id=2 with positive key after removal.
    assert_eq!(owned::poly_iheap_insert_i64(&mut heap, &mut pos, &mut keys, 2, 7), 1);
    assert_eq!(owned::poly_iheap_pop_min_i64(&mut heap, &mut pos, &mut keys), 2);

    // 2. Unsigned u64 addressable min-heap (verifies u64::MAX > 0 > ... unsigned order!).
    let mut heap_u = vec![0u64; cap + 1];
    let mut pos_u = vec![cap as u64; cap];
    let mut keys_u = vec![0u64; cap];
    for &(id, k) in &[(0u64, u64::MAX), (1, 100), (2, 10), (3, 1u64 << 63), (4, 0)] {
        let mut h = poly_iheap_insert_u64_h { heap: &mut heap_u, pos: &mut pos_u, keys: &mut keys_u };
        assert_eq!(owned::poly_iheap_insert_u64_view(&mut h, id, k), 1);
    }
    {
        let mut h = poly_iheap_decrease_key_u64_h { heap: &mut heap_u, pos: &mut pos_u, keys: &mut keys_u };
        assert_eq!(owned::poly_iheap_decrease_key_u64_view(&mut h, 0, 5), 1);
    }
    let expected_unsigned: [(u64, u64); 5] = [
        (4, 0),
        (0, 5),
        (2, 10),
        (1, 100),
        (3, 1u64 << 63),
    ];
    for &(exp_id, exp_key) in &expected_unsigned {
        assert_eq!(keys_u[0], exp_key);
        let mut h = poly_iheap_pop_min_u64_h { heap: &mut heap_u, pos: &mut pos_u, keys: &mut keys_u };
        assert_eq!(owned::poly_iheap_pop_min_u64_view(&mut h), exp_id);
    }
    assert_eq!(heap_u[cap], 0);
}
