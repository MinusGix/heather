//! The whole library, checked by the small kernel too, one that shares no code
//! with the fast one (docs/trust-base.md).
use heather_k1::{Decl, wire};
use heather_k1_modules::{Build, build_files, files};
use std::{collections::BTreeSet, fs, path::{Path, PathBuf}, process::Command};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

fn binary() -> PathBuf { env!("CARGO_BIN_EXE_heather").into() }

/// Every module under these paths, with what it imports.
fn build(paths: &[&str], skip: &[&str]) -> Build {
    fn collect(path: PathBuf, found: &mut Vec<PathBuf>) {
        if path.is_dir() {
            for entry in fs::read_dir(path).unwrap() { collect(entry.unwrap().path(), found) }
        } else if path.extension().is_some_and(|x| x == "hthr") { found.push(path) }
    }
    let lib = Path::new(ROOT).join("lib");
    let mut entries = vec![];
    // `std/num` is the folder and `std/num.hthr`.
    for path in paths {
        collect(lib.join(path), &mut entries);
        entries.extend(Some(lib.join(format!("{path}.hthr"))).filter(|file| file.exists()));
    }
    entries.retain(|path| !skip.iter().any(|skip| path.with_extension("").starts_with(lib.join(skip))));
    entries.sort();
    let sources = files::discover_all(&entries.iter().map(|p| p.as_path()).collect::<Vec<_>>(), &lib).unwrap();
    build_files(&Path::new(ROOT).join("target/k1-cache"), &sources).unwrap()
}

/// Replay these modules. `slow` proofs, and no more, may need over `steps`
/// steps or too deep a term. Those rest on the fast kernel alone.
fn replay(name: &str, build: &Build, steps: u64, slow: usize) {
    let linked = build.link(build.batches.iter().flatten().map(String::as_str)).unwrap();
    assert!(!linked.decls.iter().any(|d| matches!(d, Decl::Axiom { .. })), "{name} has an axiom");
    let path = std::env::temp_dir().join(format!("heather-library-{}-{name}.k1", std::process::id()));
    fs::write(&path, wire::encode(&linked.decls).unwrap()).unwrap();
    let out = Command::new(binary()).arg("replay").arg(&path)
        .args(["--json", "--partial", "--fuel", &steps.to_string()]).output().unwrap();
    fs::remove_file(&path).unwrap();
    let text = String::from_utf8([out.stdout, out.stderr].concat()).unwrap();
    assert!(out.status.success(), "{name}: {text}");
    let list = text.split("\"unfinished\":[").nth(1).unwrap().split(']').next().unwrap();
    let unfinished: Vec<_> = list.split(", ").filter(|id| !id.is_empty())
        .map(|id| linked.symbols[id.parse::<usize>().unwrap()]).map(|s| format!("{}::{}", s.module, s.name)).collect();
    eprintln!("{name}: {} declarations, unfinished: {unfinished:#?}", linked.decls.len());
    assert!(text.contains(&format!("\"entries\":{},\"axioms\":0,", linked.symbols.len())), "{text}");
    assert!(unfinished.len() <= slow, "{name}: {} unfinished, at most {slow} expected", unfinished.len());
}

/// Results that others build on, by group and area. A library still checks
/// without them, so the loss of one would go unnoticed.
const RESULTS: &[(&str, &str, &str)] = &[
    ("mathematics", "std::analysis", "UnifCont::ivt_nonconst Contraction::fixed_point Deriv::mul Deriv::chain Deriv::poly \
        exp::lt_iff atanh::lt_iff log::le_iff exp::add log::mul sin_sq_add_cos_sq sin::period Deriv::quotient \
        Deriv::mean_value Deriv::mono Deriv::zero_const taylor_remainder exp_taylor_remainder \
        taylor_polynomial_remainder reciprocal_taylor_remainder uniform_integral HasIntegral::bound \
        integral_derivative derivative_integral HasIntegral::adjacent derivative_of_integral Rat::integral \
        IsSup::located"),
    ("mathematics", "std::float", "nearest_even_same rounds_unique rounds_real_unique two_sum_in_range two_product_in_range \
        p3109_encode_decode p3109_decode_encode series_enclose_auto_has round_signed_correct round_at_correct \
        round_real_correct round_quot_correct round_rat_correct fproject_correct op_add_projects op_mul_projects \
        op_fma_projects op_div_projects"),
    ("cost", "std::cost", "merge_sort_comparisons merge_sort_counted perm_merge_sort sorted_merge_sort stable_merge_sort \
        merge_sort_is_sort search_questions search_finds push_all_copies count_to_flips \
        euclid_rounds UnionFind::find_in_log2_steps Recurrence::top_heavy Recurrence::balanced Recurrence::bottom_heavy \
        OrderedField::harmonic_le_log2 Int::square_not_n_log2 Loop::watched_result"),
    ("category", "std::category", "op_op recover_unit recover_forth interchange pullback_cancel_right inverse_unique \
        functor_preserves_inverse BZ2::loop_ne_refl path_assoc Yoneda::fully_faithful Yoneda::eta Yoneda::beta \
        Yoneda::natural_obj Yoneda::natural_functor curry_adjunction product_associativity pullback_pasting \
        list_join_assoc option_join_assoc nat_comp_example"),
    ("std", "std::data", "XorFilter::no_false_negatives uf_find_is_root uf_find_compress_valid uf_union_parents \
        eg_close_agrees eg_preview_spec eg_winner_minimum eg_advance_exact cc_undo_restore cc_close_connected_sound \
        cc_rollback_close FenwickTree::prefix_add FenwickTree::prefix_of nth_window nth_put_window seg_lookup_modify_other seg_query_modify SummaryMap::get_insert \
        SummaryMap::get_remove SummaryMap::to_map_insert SummaryMap::to_map_remove SummaryMap::depth_bound SummaryMap::mem_overlapping SummaryMap::overlaps_iff \
        BitTree::has_insert BitTree::has_remove BitTree::next_ge_first BitTree::prev_le_last Eytzinger::in_order_of Eytzinger::at_least_eq Eytzinger::has_iff \
        TrieMap::ext TrieMap::to_map_insert TrieMap::to_map_merge TrieMap::to_map_intersect TrieMap::to_map_difference \
        TrieMap::get_starting_with TrieMap::longest_is_longest \
        MinHeap::items_rest MinHeap::first_least MinHeap::in_order_of PriorityQueue::get_insert PriorityQueue::first_least \
        PriorityQueue::get_first SummaryMap::first_least Deque::to_list_pop_front Deque::to_list_pop_back \
        UnionFind::union_joins Equalities::explain_walks Equalities::explain_given Equalities::walk_equal Equalities::equal_values buf_undo \
        Equalities::add_joins Equalities::given_equal ClassValues::get_equal ClassValues::get_join Constraints::stays_apart \
        Constraints::keep_apart_conflict Constraints::join_conflict IncrementalCC::close_iff IncrementalCC::indexed Follows::values CCRun::undone \
        store_retain_some store_remove_other store_alloc_other \
        rh_lookup_some_iff finite_image_union tree_image_composition tree_of_list_image span_minus_has"),
    ("std", "std::graph", "Weighted::get_distances Weighted::no_distance Weighted::spanning_forest_spans \
        Weighted::spanning_forest_no_circles Weighted::spanning_forest_least Weighted::spanning_forest_size Weighted::way_iff"),
    ("std", "std::sys", "Store::key_laws Store::keys_apart Store::parts_apart verify_reg_iff regalloc_apart regalloc_ranges no_spill spills_only_if_needed"),
    ("std", "std::text", "Utf8::decode_iff Utf8::encode_injective Utf8::valid_iff Utf8::valid_up_to_is Regex::utf8_string \
        List::distance_way List::distance_least List::distance_symm List::distance_triangle List::distance_end EditRow::distance_is"),
];

fn check(name: &str, paths: &[&str], skip: &[&str], steps: u64, slow: usize) {
    heather_k1::nesting::deep(|| {
        let build = build(paths, skip);
        for (_, area, names) in RESULTS.iter().filter(|(group, ..)| *group == name) {
            let proved: BTreeSet<_> = build.modules.iter().filter(|(module, _)| module.starts_with(area))
                .flat_map(|(_, module)| module.declarations()).filter(|d| d.proof.is_some()).map(|d| d.name.as_str()).collect();
            let missing: Vec<_> = names.split_whitespace().filter(|name| !proved.contains(name)).collect();
            assert!(missing.is_empty(), "{area} no longer proves {missing:?}");
        }
        replay(name, &build, steps, slow);
    })
}

const MATHEMATICS: [&str; 9] = ["std/algebra", "std/analysis", "std/codata", "std/core", "std/float",
    "std/num", "std/order", "std/topology", "std/sys/os/linux/base"];
const ALL_STEPS: u64 = 100_000_000;

#[test]
fn mathematics_in_the_small_kernel() { check("mathematics", &MATHEMATICS, &[], ALL_STEPS, 0) }

/// Its records carry the proofs of their laws, which the small kernel checks
/// one record after another. So this runs beside the rest.
#[test]
fn category_theory_in_the_small_kernel() { check("category", &["std/category"], &[], ALL_STEPS, 0) }

/// Most of the unfinished ones rest on seven equations that Heather writes for
/// functions with several `&mut` (issues/small-kernel-repeats-shared-terms.md).
/// The others are examples that count in unary. `std/cost/native` is about the code
/// that the compiler makes, and `lib/native` isn't checked here either.
#[test]
fn costs_in_the_small_kernel() { check("cost", &["std/cost"], &["std/cost/native"], 20_000_000, 29) }

#[test]
fn heather_in_heather_in_the_small_kernel() { check("k1", &["k1"], &[], ALL_STEPS, 0) }

/// Proofs about words rely on the arithmetic of the fast kernel, and the small
/// one counts in unary. A few steps are enough to tell which they are. Some of
/// these would finish with more. In `std/number` that is 64 of 1132: 41 compute
/// with numbers, and 23 are `ring` on `Mod(n)` and equations of functions. In
/// `std/finite` and `std/graph` it is 71, besides two algorithms named below: 21
/// compute examples, and the others are about pairs, sets and tables. In `std/memory` it is 71 about its hash
/// tables, which are structures that hold finite maps. With 20 times the
/// steps, 36 of what were 79 finish, and 26 of the hash tables. The trees, tries,
/// heaps and union-find in `std/data` have 54 for the same reasons, of which 7
/// of the 8 for `BitTree` and `Eytzinger` finished with 20 times the steps, and
/// Fenwick trees and windows 12 more. The values of classes, the pairs that
/// stay apart and congruence closure on top of the union-find have 34, of which
/// 11 finish with 20 times the steps. Dijkstra's algorithm and `lower` in the
/// priority queue have 11. Kruskal's algorithm has 19: 5 examples, and theorems that
/// compare graphs, of which 5 don't finish with 20 times the steps. The UTF-8 check has 28 and the edit
/// distance 24. Of the first 20 of those, 16 don't finish with 20 times the steps either,
/// among them the program with one row: sums of words are counted in unary
/// (issues/small-kernel-opens-structures-first.md). In `std/world` it is 38, and 4
/// in `std/core/source`: texts, a `match` on error numbers, and equations of loops
/// (issues/small-kernel-repeats-shared-terms.md). `std/data/lanes`, and SHA-2 by
/// four, have 72: loops that count with a word, and what is proved of them. That such a
/// loop ends is a fact about words below 2^64, and each loop carries a copy of its proof
/// (issues/proofs-in-definitions-as-theorems.md).
/// AES and GCM have 92: the examples of the standards, facts about all 256 bytes,
/// words of 128 bits, and what is proved with them. `std/linear` has 7: large powers,
/// systems of equations that are solved, and a loop that fills a buffer.
/// The heap in `std/memory`
/// has 265, and the hash table on its blocks 111: they compute with words, and more
/// steps help few of them. When the heap had 134, one more
/// case in the small kernel would have left 92 of those
/// (issues/small-kernel-opens-numbers-under-succ.md). Two of them, `same::second_part` and
/// `examples::three`, are here since `*` on `ℕ` computes
/// (issues/small-kernel-compares-equal-spellings-by-unfolding.md).
#[test]
fn the_rest_of_std_in_the_small_kernel() {
    let done: Vec<_> = MATHEMATICS.into_iter().chain(["std/category", "std/cost"]).collect();
    check("std", &["std"], &done, 5_000_000, 1132)
}

/// What `omega` proves about a shift. The small kernel would never finish if it
/// had to open the word to see that `mul(pow(2, 9), x)` is `512 * x`.
#[test]
fn shifts_in_the_small_kernel() {
    let file = std::env::temp_dir().join(format!("heather-shifts-{}.k1", std::process::id()));
    let run = |args: &[&str]| {
        let out = Command::new(binary()).current_dir(ROOT).args(args).arg(&file).output().unwrap();
        let text = String::from_utf8([out.stdout, out.stderr].concat()).unwrap();
        assert!(out.status.success(), "{text}");
        text
    };
    run(&["wire", "crates/k1-cli/tests/shifts.hthr", "--root", "lib", "-o"]);
    let text = run(&["replay", "--partial", "--json", "--fuel", "200000"]);
    fs::remove_file(&file).unwrap();
    let ids = |key: &str| {
        let list = text.split(&format!("\"{key}\":")).nth(1).unwrap().trim_start_matches('[');
        list.split([']', '}']).next().unwrap().split(',').filter_map(|id| id.trim().parse::<usize>().ok()).collect::<Vec<_>>()
    };
    let theorems = include_str!("shifts.hthr").lines().filter(|line| line.starts_with("theorem")).count();
    let first = ids("entries")[0] - theorems;
    let unfinished: Vec<_> = ids("unfinished").into_iter().chain(ids("dependent")).filter(|&id| id >= first).collect();
    assert!(unfinished.is_empty(), "{unfinished:?} of the theorems from {first} on");
}
