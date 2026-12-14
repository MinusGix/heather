//! Live x86-64 execution tests for the upgraded `owned fn` System V ABI and
//! `crates/linked` wrapper generation (source: `lib/native/data/linked_abi_demo.hthr`):
//! - `&mut Record` (`#[repr(C)]` naturally aligned: `abi_ring_push`)
//! - `&Record` (`#[repr(C, packed)]` mixed widths `{u8, u64}`: `abi_packed_read`)
//! - 3-word return tuples via System V `sret` (`abi_triple_stats`)
//! - Typed signed `SInt(64)` slices & scalars (`abi_i64_axpy_sum`)
//! - Niche-packed `Option<NonZero64>` via `PackedRepr` (`abi_opt_nz_first`)
#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use core::num::NonZeroU64;

use heather_linked::owned::{
    self, abi_packed_read_hdr, abi_ring_push_cur,
};

#[test]
fn mut_record_repr_c_ring_push_executes_and_mutates_in_place() {
    assert_eq!(core::mem::size_of::<abi_ring_push_cur>(), 24);
    assert_eq!(core::mem::align_of::<abi_ring_push_cur>(), 8);

    let mut cur = abi_ring_push_cur { f0: 2, f1: 0, f2: 4 }; // head=2, len=0, cap=4
    let mut buf = [0u64; 4];

    // Push 4 elements wrapping around head=2 -> slots 2, 3, 0, 1.
    assert_eq!(owned::abi_ring_push(&mut cur, &mut buf, 100), 1);
    assert_eq!(cur, abi_ring_push_cur { f0: 2, f1: 1, f2: 4 });
    assert_eq!(owned::abi_ring_push(&mut cur, &mut buf, 200), 1);
    assert_eq!(owned::abi_ring_push(&mut cur, &mut buf, 300), 1);
    assert_eq!(owned::abi_ring_push(&mut cur, &mut buf, 400), 1);
    assert_eq!(cur, abi_ring_push_cur { f0: 2, f1: 4, f2: 4 });
    assert_eq!(buf, [300, 400, 100, 200]);

    // Full ring rejects push without mutating state.
    assert_eq!(owned::abi_ring_push(&mut cur, &mut buf, 500), 0);
    assert_eq!(cur, abi_ring_push_cur { f0: 2, f1: 4, f2: 4 });
    assert_eq!(buf, [300, 400, 100, 200]);

    // Non-power-of-two capacity or short buffer rejected safely.
    let mut bad = abi_ring_push_cur { f0: 0, f1: 0, f2: 3 };
    assert_eq!(owned::abi_ring_push(&mut bad, &mut buf, 1), 0);
    let mut short = abi_ring_push_cur { f0: 0, f1: 0, f2: 8 };
    assert_eq!(owned::abi_ring_push(&mut short, &mut buf, 1), 0);
}

#[test]
fn read_record_repr_c_packed_mixed_widths_executes() {
    // `{u8, u64}` packed tightly with zero interior padding = 9 bytes.
    assert_eq!(core::mem::size_of::<abi_packed_read_hdr>(), 9);
    assert_eq!(core::mem::align_of::<abi_packed_read_hdr>(), 1);

    let h1 = abi_packed_read_hdr { f0: 0x2a, f1: 1_000_000_000_000 };
    assert_eq!(owned::abi_packed_read(&h1), 1_000_000_000_042);

    let h2 = abi_packed_read_hdr { f0: 0xff, f1: u64::MAX - 10 };
    assert_eq!(owned::abi_packed_read(&h2), 0xffu64.wrapping_add(u64::MAX - 10));

    let h3 = abi_packed_read_hdr { f0: 0, f1: 0 };
    assert_eq!(owned::abi_packed_read(&h3), 0);
}

#[test]
fn three_word_sret_triple_stats_executes() {
    assert_eq!(owned::abi_triple_stats(&[]), (0, 0, 0));
    assert_eq!(owned::abi_triple_stats(&[42]), (42, 42, 42));
    assert_eq!(owned::abi_triple_stats(&[10, 3, 25, 7, 15]), (3, 25, 60));

    let big = [u64::MAX, 1, 5, 0, 100];
    let expected_sum = big.iter().fold(0u64, |acc, &x| acc.wrapping_add(x));
    assert_eq!(owned::abi_triple_stats(&big), (0, u64::MAX, expected_sum));
}

#[test]
fn signed_i64_axpy_sum_executes() {
    assert_eq!(owned::abi_i64_axpy_sum(&[], -7, 13), 13);
    assert_eq!(owned::abi_i64_axpy_sum(&[1, -2, 3, -4], 5, 10), 0);
    assert_eq!(owned::abi_i64_axpy_sum(&[-10, -20, 5], -3, -100), -25);

    // Two's complement wrapping arithmetic at i64 boundaries.
    let xs = [i64::MIN, i64::MAX, -1];
    let scale = -3i64;
    let bias = 7i64;
    let expected = xs.iter().fold(bias, |acc, &x| acc.wrapping_add(x.wrapping_mul(scale)));
    assert_eq!(owned::abi_i64_axpy_sum(&xs, scale, bias), expected);
}

#[test]
fn niche_packed_option_nonzero_first_executes() {
    let fb = NonZeroU64::new(999);
    assert_eq!(owned::abi_opt_nz_first(&[], None), None);
    assert_eq!(owned::abi_opt_nz_first(&[], fb), Some(999));
    assert_eq!(owned::abi_opt_nz_first(&[0, 0, 0], None), None);
    assert_eq!(owned::abi_opt_nz_first(&[0, 0, 0], fb), Some(999));
    assert_eq!(owned::abi_opt_nz_first(&[0, 0, 42, 99], None), Some(42));
    assert_eq!(owned::abi_opt_nz_first(&[7, 0, 42], fb), Some(7));
    assert_eq!(owned::abi_opt_nz_first(&[0, u64::MAX, 1], None), Some(u64::MAX));
}
