#![forbid(unsafe_code)]

#[path = "support/arena.rs"]
pub mod arena;
#[path = "../../k1-modules/src/files.rs"]
mod files;

use heather_k1::{Decl, Kind, wire};
use heather_syntax_v2::{Item, parse_file};
use std::{fs, path::Path};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/full/data");

// Keep the per-file allowlists in legacy declaration order. Owned swiss_has
// and SwissTable::has must consume distinct declarations.
fn target<'a>(file: &str, name: &'a str) -> Option<&'a str> {
    match file {
        "list" => match name {
            "List" => Some("List"),
            "ListElim" => Some("ListElim"),
            "List::list_elim" => Some("list_elim"),
            "List::list_elim_nil" => Some("list_elim_nil"),
            "List::list_elim_cons" => Some("list_elim_cons"),
            "List::append" => Some("append"),
            "List::cong_cons" => Some("cong_cons"),
            "List::cong_append_l" => Some("cong_append_l"),
            "ListElim::append_nil_elim" => Some("append_nil_elim"),
            "List::cong_append_r" => Some("cong_append_r"),
            "List::append_nil" => Some("append_nil"),
            "List::append_assoc" => Some("append_assoc"),
            "List::len" => Some("list_len"),
            "List::len_nil" => Some("len_nil"),
            "List::len_cons" => Some("len_cons"),
            "List::len_append" => Some("len_append"),
            "List::map" => Some("list_map"),
            "List::map_nil" => Some("map_nil"),
            "List::map_cons" => Some("map_cons"),
            "List::map_id" => Some("map_id"),
            "List::map_map" => Some("map_map"),
            "List::map_append" => Some("map_append"),
            "List::len_map" => Some("len_map"),
            "List::rev" => Some("rev"),
            "List::rev_acc" => Some("rev_acc"),
            "List::rev_fast" => Some("rev_fast"),
            "List::rev_acc_eq" => Some("rev_acc_eq"),
            "List::rev_fast_eq_rev" => Some("rev_fast_eq_rev"),
            "List::rev_eq_rev_fast" => Some("rev_eq_rev_fast"),
            "List::rev_append" => Some("rev_append"),
            "List::rev_involutive" => Some("rev_involutive"),
            "List::rev_len" => Some("rev_len"),
            "List::foldr" => Some("list_foldr"),
            "List::foldl" => Some("list_foldl"),
            "ForStep" => Some("ForStep"),
            "ForStep::state" => Some("state"),
            "List::for_in" => Some("for_in"),
            "List::for_m" => Some("for_m"),
            "List::traverse" => Some("traverse"),
            "cong_fn" => Some("cong_fn"),
            "List::foldr_append" => Some("foldr_append"),
            "ListAlg" => Some("ListAlg"),
            "ListAlg::list_fold" => Some("list_fold"),
            "ListAlg::list_fold_nil" => Some("list_fold_nil"),
            "ListAlg::list_fold_cons" => Some("list_fold_cons"),
            "ListAlg::list_fold_unique" => Some("list_fold_unique"),
            "ListAlg::list_fold_fusion" => Some("list_fold_fusion"),
            "ListAlg::list_fold_is_foldr" => Some("list_fold_is_foldr"),
            "List::foldl_append" => Some("foldl_append"),
            "List::foldl_rev" => Some("foldl_rev"),
            "List::foldl_len" => Some("foldl_len"),
            "List::foldl_induct" => Some("foldl_induct"),
            "List::foldl_invariant" => Some("foldl_invariant"),
            "List::filter" => Some("list_filter"),
            "List::take" => Some("take"),
            "List::drop" => Some("drop"),
            "List::take_append_drop" => Some("take_append_drop"),
            "List::drop_succ" => Some("drop_succ"),
            "List::take_zero" => Some("take_zero"),
            "List::drop_zero" => Some("drop_zero"),
            "List::len_take" => Some("len_take"),
            "List::len_drop" => Some("len_drop"),
            "List::drop_take" => Some("drop_take"),
            "List::drop_drop" => Some("drop_drop"),
            "List::take_take" => Some("take_take"),
            "List::take_append_len" => Some("take_append_len"),
            "List::take_len" => Some("take_len"),
            "List::len_filter" => Some("len_filter"),
            "List::filter_append" => Some("filter_append"),
            "List::filter_filter" => Some("filter_filter"),
            "List::filter_map" => Some("filter_map"),
            "List::len_filter_cons" => Some("len_filter_cons"),
            "List::count" => Some("list_count"),
            "List::count_nil" => Some("count_nil"),
            "List::count_cons" => Some("count_cons"),
            "List::count_append" => Some("count_append"),
            "List::count_eq_len_filter" => Some("count_eq_len_filter"),
            "List::onto_first" => Some("onto_first"),
            "List::split_onto" => Some("list_split_onto"),
            "List::split_by" => Some("list_split_by"),
            "List::non_empty" => Some("non_empty"),
            "List::replicate" => Some("replicate"),
            "List::len_replicate" => Some("len_replicate"),
            "List::range" => Some("range"),
            "List::len_range" => Some("len_range"),
            "List::range_from" => Some("range_from"),
            "List::len_range_from" => Some("len_range_from"),
            "List::count_from" => Some("count_from"),
            "List::len_count_from" => Some("len_count_from"),
            "List::zip" => Some("zip"),
            "List::len_zip" => Some("len_zip"),
            "List::zip_map_fst" => Some("zip_map_fst"),
            "List::zip_map_snd" => Some("zip_map_snd"),
            "List::zip_swap" => Some("zip_swap"),
            "Mem" => Some("list_Mem"),
            "not_mem_nil" => Some("not_mem_nil"),
            "mem_head" => Some("mem_head"),
            "List::mem_cons" => Some("mem_cons"),
            "List::mem_append_l" => Some("mem_append_l"),
            "List::mem_append_r" => Some("mem_append_r"),
            "List::mem_append" => Some("mem_append"),
            "List::mem_append_iff" => Some("mem_append_iff"),
            "List::mem_map" => Some("mem_map"),
            "List::mem_filter" => Some("mem_filter"),
            "List::filter_cong_mem" => Some("filter_cong_mem"),
            "List::mem_filter_holds" => Some("mem_filter_holds"),
            "List::mem_take" => Some("mem_take"),
            "List::mem_drop" => Some("mem_drop"),
            "List::mem_rev" => Some("mem_rev"),
            "List::head" => Some("head"),
            "List::tail" => Some("list_tail"),
            "List::last" => Some("last"),
            "List::nth" => Some("list_nth"),
            "List::nth_replicate" => Some("nth_replicate"),
            "List::nth_append_l" => Some("nth_append_l"),
            "List::nth_append_r" => Some("nth_append_r"),
            "List::nth_append_lt" => Some("nth_append_lt"),
            "List::nth_append_ge" => Some("nth_append_ge"),
            "List::nth_map" => Some("nth_map"),
            "List::nth_past_end" => Some("nth_past_end"),
            "List::nth_drop" => Some("nth_drop"),
            "List::nth_mem" => Some("nth_mem"),
            "List::mem_to_nth" => Some("mem_to_nth"),
            "List::nth_some_below" => Some("nth_some_below"),
            "List::nth_present" => Some("nth_present"),
            "List::ext_nth" => Some("ext_nth"),
            "List::nth_map_some" => Some("nth_map_some"),
            "List::update" => Some("list_update"),
            "List::len_update" => Some("len_update"),
            "List::nth_update_here" => Some("nth_update_here"),
            "List::nth_update_other" => Some("nth_update_other"),
            "List::nth_update_none" => Some("nth_update_none"),
            "List::update_nth_self" => Some("update_nth_self"),
            "List::update_past" => Some("update_past"),
            "List::update_same" => Some("update_same"),
            "List::update_other_same" => Some("update_other_same"),
            "List::to_vector" => Some("to_vector"),
            "List::is_nil" => Some("list_is_nil"),
            "List::nonempty" => Some("nonempty"),
            "List::all" => Some("list_all"),
            "List::head_or" => Some("head_or"),
            "List::nil_ne_cons" => Some("nil_ne_cons"),
            "List::cons_ne_nil" => Some("cons_ne_nil"),
            "List::cong_head" => Some("cong_head"),
            "List::cong_tail" => Some("cong_tail"),
            "List::cons_eq" => Some("cons_eq"),
            "List::cons_inj" => Some("cons_inj"),
            "List::list_eq_dec" => Some("list_eq_dec"),
            "List::list_eq_bit" => Some("list_eq_bit"),
            "List::list_eq_bit_reflects" => Some("list_eq_bit_reflects"),
            "List::at_fin" => Some("at_fin"),
            "List::at_below" => Some("at_below"),
            "List::at" => Some("list_at"),
            "List::at_nth" => Some("at_nth"),
            "List::at_squashed" => Some("at_squashed"),
            "List::at_squashed_append_left" => Some("at_squashed_append_left"),
            "List::at_squashed_snoc_last" => Some("at_squashed_snoc_last"),
            "List::nth_past_none" => Some("list_nth_past_none"),
            "List::nth_snoc_here" => Some("list_nth_snoc_here"),
            "List::nth_snoc_other" => Some("list_nth_snoc_other"),
            "List::at_of_nth_eq" => Some("at_of_nth_eq"),
            "List::at_of_nth" => Some("list_at_of_nth"),
            "List::at_update_same" => Some("at_update_same"),
            "List::at_update_other" => Some("at_update_other"),
            "List::sum_map" => Some("list_sum_map"),
            "List::sum_map_nil" => Some("sum_map_nil"),
            "List::sum_map_cons" => Some("sum_map_cons"),
            "List::sum_map_append" => Some("sum_map_append"),
            "List::count_eq_sum_map" => Some("count_eq_sum_map"),
            "List::sum_map_swap_ends" => Some("sum_map_swap_ends"),
            "List::sum_map_update_nth" => Some("sum_map_update_nth"),
            "List::sum_map_update" => Some("sum_map_update"),
            "List::sum_map_update_past" => Some("sum_map_update_past"),
            "List::sum_map_pos_split" => Some("sum_map_pos_split"),
            "List::sum_map_pos" => Some("sum_map_pos"),
            "List::sum_map_const" => Some("sum_map_const"),
            "List::sum_map_le_mul" => Some("sum_map_le_mul"),
            "List::sum_map_add" => Some("sum_map_add"),
            "List::mem_map_inv" => Some("mem_map_inv"),
            "List::NoDup" => Some("list_NoDup"),
            "List::nodup_map" => Some("nodup_map"),
            "List::nodup_append" => Some("nodup_append"),
            "List::all_bit" => Some("list_all_bit"),
            "List::any_bit" => Some("list_any_bit"),
            "List::all_bit_sound" => Some("all_bit_sound"),
            "List::all_bit_refute" => Some("all_bit_refute"),
            "List::any_bit_sound" => Some("any_bit_sound"),
            "List::any_bit_refute" => Some("any_bit_refute"),
            "List::all_bit_reflects" => Some("all_bit_reflects"),
            "List::any_bit_reflects" => Some("any_bit_reflects"),
            "List::member" => Some("list_member"),
            "List::member_reflects" => Some("member_reflects"),
            "List::all_bit_true_iff" => Some("all_bit_true_iff"),
            "List::all_bit_false_iff" => Some("all_bit_false_iff"),
            "List::any_bit_true_iff" => Some("any_bit_true_iff"),
            "List::any_bit_false_iff" => Some("any_bit_false_iff"),
            "List::all_bit_true_split" => Some("all_bit_true_split"),
            "List::all_bit_false_split" => Some("all_bit_false_split"),
            "List::any_bit_true_split" => Some("any_bit_true_split"),
            "List::any_bit_false_split" => Some("any_bit_false_split"),
            "List::all_bit_true_by" => Some("all_bit_true_by"),
            "List::any_bit_false_by" => Some("any_bit_false_by"),
            "List::member_true_iff" => Some("member_true_iff"),
            "List::member_false_iff" => Some("member_false_iff"),
            "List::find" => Some("list_find"),
            "List::find_sound" => Some("list_find_sound"),
            "List::find_none" => Some("list_find_none"),
            "List::product" => Some("list_product"),
            "List::mem_product" => Some("mem_product"),
            "List::mem_product_fst" => Some("mem_product_fst"),
            "List::nodup_product" => Some("nodup_product"),
            "List::Dup" => Some("Dup"),
            "List::not_dup_of_nodup" => Some("not_dup_of_nodup"),
            "List::mem_dec" => Some("mem_dec"),
            "List::nodup_dec" => Some("nodup_dec"),
            "List::dup_map" => Some("dup_map"),
            "List::len_product" => Some("len_product"),
            "List::collision" => Some("collision"),
            "List::collision_sound" => Some("collision_sound"),
            "List::append_nil_parts" => Some("append_nil_parts"),
            "List::Pairwise" => Some("Pairwise"),
            "List::pairwise_nil" => Some("pairwise_nil"),
            "List::pairwise_cons" => Some("pairwise_cons"),
            "List::pairwise_mono" => Some("pairwise_mono"),
            "List::pairwise_nth" => Some("pairwise_nth"),
            "List::pairwise_mem_ne" => Some("pairwise_mem_ne"),
            "List::pairwise_sym_mem_ne" => Some("pairwise_sym_mem_ne"),
            "List::pairwise_nodup" => Some("pairwise_nodup"),
            "List::pairwise_append" => Some("pairwise_append"),
            "List::pairwise_filter" => Some("pairwise_filter"),
            "List::pairwise_map" => Some("pairwise_map"),
            _ => None,
        },
        "fintype_card" => match name {
            "Fintype::nodup_len_le" => Some("nodup_len_le"),
            "Fintype::card_unique" => Some("card_unique"),
            "Fintype::enumeration_perm" => Some("enumeration_perm"),
            "Fintype::card_le_of_injective" => Some("card_le_of_injective"),
            "Fintype::card_le_of_surjective" => Some("card_le_of_surjective"),
            "Fintype::card_eq_of_bijective" => Some("card_eq_of_bijective"),
            "Fintype::pigeonhole" => Some("pigeonhole"),
            "Fintype::card_option" => Some("card_option"),
            "Fintype::card_pair" => Some("card_pair"),
            "Fintype::card_or" => Some("card_or"),
            "Fintype::card_fin" => Some("card_fin"),
            "Fintype::chain_len_le" => Some("chain_len_le"),
            "Fintype::collision" => Some("finite_collision"),
            "Fintype::collision_sound" => Some("finite_collision_sound"),
            _ => None,
        },
        "bitset" => match name {
            "bit_at_zero_bv" => Some("bit_at_zero_bv"),
            "u64_zero_bit_at" => Some("u64_zero_bit_at"),
            "bit_at_bor" => Some("bit_at_bor"),
            "bit_at_band" => Some("bit_at_band"),
            "bit_at_complement" => Some("bit_at_complement"),
            "single_bit" => Some("single_bit"),
            "bit_at_single_bit_same" => Some("bit_at_single_bit_same"),
            "bit_at_single_bit_other" => Some("bit_at_single_bit_other"),
            "word_at" => Some("word_at"),
            "words_or_at" => Some("words_or_at"),
            "word_at_or_at_other" => Some("word_at_or_at_other"),
            "words_clear_at" => Some("words_clear_at"),
            "word_at_clear_at_same_bit" => Some("word_at_clear_at_same_bit"),
            "word_at_clear_at_other" => Some("word_at_clear_at_other"),
            "words_union" => Some("words_union"),
            "words_inter" => Some("words_inter"),
            "words_minus" => Some("words_minus"),
            "bit_at_and_not" => Some("bit_at_and_not"),
            "word_at_union_bit" => Some("word_at_union_bit"),
            "word_at_inter_bit" => Some("word_at_inter_bit"),
            "word_at_minus_bit" => Some("word_at_minus_bit"),
            "BitSet" => Some("BitSet"),
            "BitSet::empty" => Some("bit_empty"),
            "BitSet::clear" => Some("bit_clear"),
            "BitSet::has" => Some("bit_has"),
            "BitSet::Has" => Some("bit_Has"),
            "BitSet::has_dec" => Some("bit_has_dec"),
            "BitSet::Mem" => Some("bit_Mem"),
            "BitSet::count_lt" => Some("count_lt"),
            "BitSet::insert" => Some("bit_insert"),
            "BitSet::adjoin" => Some("bit_adjoin"),
            "BitSet::remove" => Some("bit_remove"),
            "BitSet::union" => Some("bit_union"),
            "BitSet::inter" => Some("bit_inter"),
            "BitSet::minus" => Some("bit_minus"),
            "div64_mod64_ne" => Some("div64_mod64_ne"),
            "BitSet::has_empty" => Some("bit_has_empty"),
            "BitSet::not_has_empty" => Some("bit_not_has_empty"),
            "BitSet::not_has_clear" => Some("bit_not_has_clear"),
            "word_at_or_at_same_bit" => Some("word_at_or_at_same_bit"),
            "bool_or_true_r" => Some("bool_or_true_r"),
            "BitSet::has_insert_same" => Some("bit_has_insert_same"),
            "BitSet::has_insert_other" => Some("bit_has_insert_other"),
            "BitSet::has_remove_same" => Some("bit_has_remove_same"),
            "BitSet::not_has_remove_same" => Some("bit_not_has_remove_same"),
            "BitSet::has_remove_other" => Some("bit_has_remove_other"),
            "BitSet::Has_remove_other" => Some("bit_Has_remove_other"),
            "BitSet::has_union" => Some("bit_has_union"),
            "BitSet::has_inter" => Some("bit_has_inter"),
            "BitSet::has_minus" => Some("bit_has_minus"),
            "BitSet::count_lt_zero" => Some("count_lt_zero"),
            "BitSet::count_lt_empty" => Some("count_lt_empty"),
            "BitSet::count_lt_le_bound" => Some("count_lt_le_bound"),
            "BitSet::count_lt_congr" => Some("count_lt_congr"),
            "BitSet::count_lt_insert_fresh" => Some("count_lt_insert_fresh"),
            "BitSet::count_lt_insert_present" => Some("count_lt_insert_present"),
            "BitSet::count_lt_insert_ge" => Some("count_lt_insert_ge"),
            "BitSet::count_lt_remove_present" => Some("count_lt_remove_present"),
            "BitSet::count_lt_mono" => Some("count_lt_mono"),
            _ => None,
        },
        "ring_buffer" => match name {
            "wrap_add" => Some("wrap_add"),
            "wrap_add_lt_eq" => Some("wrap_add_lt_eq"),
            "wrap_add_ge_eq" => Some("wrap_add_ge_eq"),
            "wrap_add_lt" => Some("wrap_add_lt"),
            "wrap_add_inj" => Some("wrap_add_inj"),
            "wrap_add_ne" => Some("wrap_add_ne"),
            "wrap_add_step" => Some("wrap_add_step"),
            "list_at_squashed_of_nth" => Some("list_at_squashed_of_nth"),
            "list_nth_of_at_squashed" => Some("list_nth_of_at_squashed"),
            "list_at_squashed_update_same" => Some("list_at_squashed_update_same"),
            "list_at_squashed_update_other" => Some("list_at_squashed_update_other"),
            "RingValid" => Some("RingValid"),
            "RingBuffer" => Some("RingBuffer"),
            "RingBuffer::new" => Some("ring_new"),
            "RingBuffer::len" => Some("ring_len"),
            "RingBuffer::cap" => Some("ring_cap"),
            "RingBuffer::len_le_cap" => Some("ring_len_le_cap"),
            "RingBuffer::at" => Some("ring_at"),
            "RingBuffer::push_back" => Some("ring_push_back"),
            "RingBuffer::pop_front" => Some("ring_pop_front"),
            "RingBuffer::put" => Some("ring_put"),
            "RingBuffer::clear" => Some("ring_clear"),
            "RingBuffer::len_new" => Some("ring_len_new"),
            "RingBuffer::cap_new" => Some("ring_cap_new"),
            "RingBuffer::len_clear" => Some("ring_len_clear"),
            "RingBuffer::cap_clear" => Some("ring_cap_clear"),
            "RingBuffer::len_push_back" => Some("ring_len_push_back"),
            "RingBuffer::cap_push_back" => Some("ring_cap_push_back"),
            "RingBuffer::at_push_back_last" => Some("ring_at_push_back_last"),
            "RingBuffer::at_push_back_prior" => Some("ring_at_push_back_prior"),
            "RingBuffer::len_pop_front" => Some("ring_len_pop_front"),
            "RingBuffer::cap_pop_front" => Some("ring_cap_pop_front"),
            "RingBuffer::len_pop_lt_cap" => Some("ring_len_pop_lt_cap"),
            "RingBuffer::at_pop_front" => Some("ring_at_pop_front"),
            "RingBuffer::len_put" => Some("ring_len_put"),
            "RingBuffer::cap_put" => Some("ring_cap_put"),
            "RingBuffer::at_put_same" => Some("ring_at_put_same"),
            "RingBuffer::at_put_other" => Some("ring_at_put_other"),
            "RingBuffer::Mem" => Some("ring_Mem"),
            _ => None,
        },
        "sorted_vec" => match name {
            "AllGt" => Some("AllGt"),
            "StrictlySorted" => Some("StrictlySorted"),
            "all_gt_weaken" => Some("all_gt_weaken"),
            "all_gt_mem" => Some("all_gt_mem"),
            "all_gt_not_mem" => Some("all_gt_not_mem"),
            "all_gt_at" => Some("all_gt_at"),
            "sorted_mono_lt" => Some("sorted_mono_lt"),
            "sorted_mono_le" => Some("sorted_mono_le"),
            "list_nth_of_at_sq" => Some("list_nth_of_at_sq"),
            "mem_of_at_sq" => Some("mem_of_at_sq"),
            "exists_at_sq_of_mem" => Some("exists_at_sq_of_mem"),
            "half2" => Some("half2"),
            "half2_bounds" => Some("half2_bounds"),
            "bsearch_fuel" => Some("bsearch_fuel"),
            "LowerBoundSpec" => Some("LowerBoundSpec"),
            "nth_or_at" => Some("nth_or_at"),
            "bsearch_fuel_spec" => Some("bsearch_fuel_spec"),
            "sorted_insert" => Some("sorted_insert"),
            "all_gt_sorted_insert" => Some("all_gt_sorted_insert"),
            "sorted_insert_sorted" => Some("sorted_insert_sorted"),
            "mem_sorted_insert_same" => Some("mem_sorted_insert_same"),
            "mem_sorted_insert_other" => Some("mem_sorted_insert_other"),
            "sorted_remove" => Some("sorted_remove"),
            "all_gt_sorted_remove" => Some("all_gt_sorted_remove"),
            "sorted_remove_sorted" => Some("sorted_remove_sorted"),
            "not_mem_sorted_remove_same" => Some("not_mem_sorted_remove_same"),
            "mem_sorted_remove_other" => Some("mem_sorted_remove_other"),
            "SortedVec" => Some("SortedVec"),
            "SortedVec::empty" => Some("vec_empty"),
            "SortedVec::clear" => Some("vec_clear"),
            "SortedVec::len" => Some("vec_len"),
            "SortedVec::Mem" => Some("vec_Mem"),
            "SortedVec::at" => Some("vec_at"),
            "SortedVec::lower_bound" => Some("vec_lower_bound"),
            "SortedVec::has" => Some("vec_has"),
            "SortedVec::min" => Some("vec_min"),
            "SortedVec::insert" => Some("vec_insert"),
            "SortedVec::remove" => Some("vec_remove"),
            "SortedVec::len_empty" => Some("vec_len_empty"),
            "SortedVec::len_clear" => Some("vec_len_clear"),
            "sorted_vec_lb_spec" => Some("sorted_vec_lb_spec"),
            "SortedVec::lower_bound_le" => Some("lower_bound_le"),
            "SortedVec::lower_bound_below" => Some("lower_bound_below"),
            "SortedVec::lower_bound_above" => Some("lower_bound_above"),
            "nth_past_none_nat" => Some("nth_past_none_nat"),
            "SortedVec::has_reflects" => Some("has_reflects"),
            "SortedVec::min_le_all" => Some("min_le_all"),
            "SortedVec::mem_insert_same" => Some("mem_insert_same"),
            "SortedVec::mem_insert_other" => Some("mem_insert_other"),
            "SortedVec::not_mem_remove_same" => Some("not_mem_remove_same"),
            "SortedVec::mem_remove_other" => Some("mem_remove_other"),
            _ => None,
        },
        "slot_map" => match name {
            "SlotKey" => Some("SlotKey"),
            "SlotKey::ext" => Some("slot_ext"),
            "SlotEntry" => Some("SlotEntry"),
            "SlotEntry::gen" => Some("slot_gen"),
            "SlotEntry::clear_entry" => Some("clear_entry"),
            "count_occ" => Some("count_occ"),
            "count_occ_snoc_occ" => Some("count_occ_snoc_occ"),
            "SlotEntry::occupancy" => Some("occupancy"),
            "count_occ_eq_sum_map" => Some("count_occ_eq_sum_map"),
            "count_occ_update_vac_to_occ" => Some("count_occ_update_vac_to_occ"),
            "count_occ_update_occ_to_vac" => Some("count_occ_update_occ_to_vac"),
            "count_occ_clear" => Some("count_occ_clear"),
            "nth_snoc_here" => Some("nth_snoc_here"),
            "nth_snoc_other" => Some("nth_snoc_other"),
            "nth_past_none" => Some("nth_past_none"),
            "nth_map" => Some("slot_nth_map"),
            "SlotMapValid" => Some("SlotMapValid"),
            "SlotMap" => Some("SlotMap"),
            "SlotMap::empty" => Some("slot_empty"),
            "SlotMap::len" => Some("slot_len"),
            "SlotMap::Has" => Some("slot_Has"),
            "SlotMap::Stale" => Some("slot_Stale"),
            "SlotEntry::occ_inj_gen" => Some("slot_occ_inj_gen"),
            "SlotEntry::occ_inj_val" => Some("slot_occ_inj_val"),
            "slot_at_opt" => Some("slot_at_opt"),
            "SlotMap::at" => Some("slot_at"),
            "SlotMap::at_val_of_nth" => Some("slot_at_val_of_nth"),
            "SlotMap::nth_of_at_val" => Some("slot_nth_of_at_val"),
            "slot_alloc_go" => Some("slot_alloc_go"),
            "SlotMap::alloc" => Some("slot_alloc"),
            "slot_remove_entry" => Some("slot_remove_entry"),
            "slot_remove_opt" => Some("slot_remove_opt"),
            "SlotMap::remove" => Some("slot_remove"),
            "SlotMap::clear" => Some("slot_clear"),
            "SlotMap::not_has_empty" => Some("slot_not_has_empty"),
            "SlotMap::len_empty" => Some("slot_len_empty"),
            "SlotMap::not_has_clear" => Some("slot_not_has_clear"),
            "SlotMap::len_clear" => Some("slot_len_clear"),
            "slot_alloc_go_len" => Some("slot_alloc_go_len"),
            "SlotMap::len_alloc" => Some("slot_len_alloc"),
            "slot_alloc_go_nth_fresh" => Some("slot_alloc_go_nth_fresh"),
            "SlotMap::alloc_nth_fresh" => Some("slot_alloc_nth_fresh"),
            "SlotMap::has_alloc_fresh" => Some("slot_has_alloc_fresh"),
            "slot_alloc_go_not_has_before" => Some("slot_alloc_go_not_has_before"),
            "SlotMap::not_has_alloc_before" => Some("slot_not_has_alloc_before"),
            "slot_alloc_go_nth_other" => Some("slot_alloc_go_nth_other"),
            "SlotMap::alloc_nth_other" => Some("slot_alloc_nth_other"),
            "SlotMap::has_alloc_other" => Some("slot_has_alloc_other"),
            "SlotMap::get_alloc_fresh" => Some("slot_get_alloc_fresh"),
            "SlotMap::get_alloc_other" => Some("slot_get_alloc_other"),
            "slot_remove_entry_not_has_same" => Some("slot_remove_entry_not_has_same"),
            "slot_remove_opt_not_has_same" => Some("slot_remove_opt_not_has_same"),
            "SlotMap::not_has_remove_same" => Some("slot_not_has_remove_same"),
            "slot_remove_entry_nth_other" => Some("slot_remove_entry_nth_other"),
            "slot_remove_opt_nth_other" => Some("slot_remove_opt_nth_other"),
            "SlotMap::remove_nth_other" => Some("slot_remove_nth_other"),
            "SlotMap::has_remove_other" => Some("slot_has_remove_other"),
            "SlotMap::get_remove_other" => Some("slot_get_remove_other"),
            "SlotMap::stale_not_has" => Some("slot_stale_not_has"),
            "slot_remove_entry_makes_stale" => Some("slot_remove_entry_makes_stale"),
            "slot_remove_opt_makes_stale" => Some("slot_remove_opt_makes_stale"),
            "SlotMap::remove_makes_stale" => Some("slot_remove_makes_stale"),
            "slot_alloc_go_stale_preserved" => Some("slot_alloc_go_stale_preserved"),
            "SlotMap::stale_preserved_alloc" => Some("slot_stale_preserved_alloc"),
            "slot_remove_entry_stale_preserved" => Some("slot_remove_entry_stale_preserved"),
            "slot_remove_opt_stale_preserved" => Some("slot_remove_opt_stale_preserved"),
            "SlotMap::stale_preserved_remove" => Some("slot_stale_preserved_remove"),
            "SlotMap::stale_preserved_clear" => Some("slot_stale_preserved_clear"),
            _ => None,
        },
        "swiss_table" => match name {
            "SwissEntry" => Some("SwissEntry"),
            "owned_set_ctrl_byte" => Some("owned_set_ctrl_byte"),
            "swiss_scan_group" => Some("swiss_scan_group"),
            "swiss_find_slot" => Some("swiss_find_slot"),
            "swiss_find_avail" => Some("swiss_find_avail"),
            "swiss_has" => Some("owned_swiss_has"),
            "swiss_get_or" => Some("swiss_get_or"),
            "swiss_probe_insert" => Some("swiss_probe_insert"),
            "swiss_commit_insert" => Some("swiss_commit_insert"),
            "swiss_remove" => Some("owned_swiss_remove"),
            "swiss_clear" => Some("owned_swiss_clear"),
            "ctrl_at" => Some("ctrl_at"),
            "ctrl_byte_at" => Some("ctrl_byte_at"),
            "slot_at" => Some("swiss_slot_at"),
            "ctrl_at_put_same" => Some("ctrl_at_put_same"),
            "ctrl_at_put_other" => Some("ctrl_at_put_other"),
            "slot_at_put_same" => Some("slot_at_put_same"),
            "slot_at_put_other" => Some("slot_at_put_other"),
            "slot_idx_inj" => Some("slot_idx_inj"),
            "slot_idx_ne" => Some("slot_idx_ne"),
            "dec_slot_pair" => Some("dec_slot_pair"),
            "ctrl_byte_at_put_same" => Some("ctrl_byte_at_put_same"),
            "ctrl_byte_at_put_other" => Some("ctrl_byte_at_put_other"),
            "valid_ctrl_put_byte" => Some("valid_ctrl_put_byte"),
            "SlotFull" => Some("SlotFull"),
            "slot_full_of_eq" => Some("slot_full_of_eq"),
            "SlotEmpty" => Some("SlotEmpty"),
            "SlotDeleted" => Some("SlotDeleted"),
            "SlotAvail" => Some("SlotAvail"),
            "GroupHasEmpty" => Some("GroupHasEmpty"),
            "HasKeyAt" => Some("HasKeyAt"),
            "HasBindingAt" => Some("HasBindingAt"),
            "SwissHas" => Some("PhysicalHas"),
            "SwissMaps" => Some("SwissMaps"),
            "byte_is_full" => Some("byte_is_full"),
            "byte_is_empty" => Some("byte_is_empty"),
            "word_count_below" => Some("word_count_below"),
            "word_count_full" => Some("word_count_full"),
            "word_count_empty" => Some("word_count_empty"),
            "list_count_full" => Some("list_count_full"),
            "list_count_empty" => Some("list_count_empty"),
            "byte_is_full_of_lt" => Some("byte_is_full_of_lt"),
            "byte_is_full_of_ge" => Some("byte_is_full_of_ge"),
            "byte_is_empty_of_eq" => Some("byte_is_empty_of_eq"),
            "byte_is_empty_of_ne" => Some("byte_is_empty_of_ne"),
            "byte_full_add_empty_le" => Some("byte_full_add_empty_le"),
            "word_count_below_le" => Some("word_count_below_le"),
            "word_count_full_add_empty_le" => Some("word_count_full_add_empty_le"),
            "list_count_full_add_empty_le" => Some("list_count_full_add_empty_le"),
            "word_count_below_set" => Some("word_count_below_set"),
            "word_count_full_set" => Some("word_count_full_set"),
            "word_count_empty_set" => Some("word_count_empty_set"),
            "list_count_word_put" => Some("list_count_word_put"),
            "list_count_full_put" => Some("list_count_full_put"),
            "list_count_empty_put" => Some("list_count_empty_put"),
            "word_count_empty_below_pos" => Some("word_count_empty_below_pos"),
            "list_count_empty_pos_exists" => Some("list_count_empty_pos_exists"),
            "SwissValid" => Some("SwissValid"),
            "swiss_valid_counts_le" => Some("swiss_valid_counts_le"),
            "group_slot_toNat" => Some("group_slot_toNat"),
            "slot_div8_mod8" => Some("slot_div8_mod8"),
            "ScanMaskSpec" => Some("ScanMaskSpec"),
            "scan_mask_spec_zero" => Some("scan_mask_spec_zero"),
            "scan_mask_spec_hit" => Some("scan_mask_spec_hit"),
            "scan_mask_spec_miss" => Some("scan_mask_spec_miss"),
            "ctrl_mask_zero_of_no_tries" => Some("ctrl_mask_zero_of_no_tries"),
            "swiss_scan_group_run_spec" => Some("swiss_scan_group_run_spec"),
            "ScanGroupSpec" => Some("ScanGroupSpec"),
            "swiss_scan_group_spec" => Some("swiss_scan_group_spec"),
            "SwissGeom" => Some("SwissGeom"),
            "swiss_valid_geom" => Some("swiss_valid_geom"),
            "FindSlotSpec" => Some("FindSlotSpec"),
            "find_slot_spec_hit" => Some("find_slot_spec_hit"),
            "find_slot_spec_absent" => Some("find_slot_spec_absent"),
            "no_key_in_group_of_scan_cap" => Some("no_key_in_group_of_scan_cap"),
            "ProbeScan" => Some("ProbeScan"),
            "probe_scan_spec" => Some("probe_scan_spec"),
            "absent_of_empty_stop" => Some("absent_of_empty_stop"),
            "absent_of_full_probe" => Some("absent_of_full_probe"),
            "probe_advance_next" => Some("probe_advance_next"),
            "swiss_find_slot_run_spec" => Some("swiss_find_slot_run_spec"),
            "swiss_find_slot_spec" => Some("swiss_find_slot_spec"),
            "swiss_has_spec" => Some("swiss_has_spec"),
            "swiss_get_or_hit" => Some("swiss_get_or_hit"),
            "swiss_get_or_miss" => Some("swiss_get_or_miss"),
            "ValidAvailSlot" => Some("ValidAvailSlot"),
            "ProbeInsertSpec" => Some("ProbeInsertSpec"),
            "pick_next_res" => Some("pick_next_res"),
            "next_res_valid" => Some("next_res_valid"),
            "full_probe_has_empty" => Some("full_probe_has_empty"),
            "swiss_probe_insert_run_spec" => Some("swiss_probe_insert_run_spec"),
            "swiss_probe_insert_spec" => Some("swiss_probe_insert_spec"),
            "swiss_has_iff_of_maps_iff" => Some("swiss_has_iff_of_maps_iff"),
            "InsertResultSpec" => Some("InsertResultSpec"),
            "InsertResultSpec::has_other" => Some("insert_has_other"),
            "other_slot_of_key" => Some("other_slot_of_key"),
            "other_lane_of_key" => Some("other_lane_of_key"),
            "other_lane_of_full" => Some("other_lane_of_full"),
            "slot_at_put_other_lane" => Some("slot_at_put_other_lane"),
            "vacant_after_write" => Some("vacant_after_write"),
            "slot_key_preserved" => Some("slot_key_preserved"),
            "slot_value_written" => Some("slot_value_written"),
            "slot_key_written" => Some("slot_key_written"),
            "ctrl_count_delta" => Some("ctrl_count_delta"),
            "key_at_write" => Some("key_at_write"),
            "ctrl_byte_away" => Some("ctrl_byte_away"),
            "CtrlWrite" => Some("CtrlWrite"),
            "group_empty_before_write" => Some("group_empty_before_write"),
            "commit_next_len" => Some("commit_next_len"),
            "commit_next_emp" => Some("commit_next_emp"),
            "swiss_update_valid" => Some("swiss_update_valid"),
            "swiss_insert_fresh_valid" => Some("swiss_insert_fresh_valid"),
            "CommitInsertSpec" => Some("CommitInsertSpec"),
            "FreshCommit" => Some("FreshCommit"),
            "FreshCommit::remaining" => Some("remaining"),
            "fresh_commit" => Some("fresh_commit"),
            "swiss_commit_insert_spec" => Some("swiss_commit_insert_spec"),
            "remove_next_len" => Some("remove_next_len"),
            "remove_next_emp" => Some("remove_next_emp"),
            "RemoveResultSpec" => Some("RemoveResultSpec"),
            "RemoveResultSpec::has_other" => Some("remove_has_other"),
            "swiss_remove_present_valid" => Some("swiss_remove_present_valid"),
            "swiss_remove_spec" => Some("swiss_remove_spec"),
            "AllEmptyCtrl" => Some("AllEmptyCtrl"),
            "all_empty_counts" => Some("all_empty_counts"),
            "swiss_all_empty_valid" => Some("swiss_all_empty_valid"),
            "ClearRunSpec" => Some("ClearRunSpec"),
            "swiss_clear_run_spec" => Some("swiss_clear_run_spec"),
            "swiss_clear_spec" => Some("swiss_clear_spec"),
            "SwissTable" => Some("SwissTable"),
            "all_empty_replicate" => Some("all_empty_replicate"),
            "SwissTable::with_log_groups" => Some("swiss_with_log_groups"),
            "SwissTable::Has" => Some("SwissHas"),
            "SwissTable::has" => Some("swiss_has"),
            "SwissTable::len" => Some("swiss_len"),
            "SwissTable::cap" => Some("swiss_cap"),
            "SwissTable::empties" => Some("swiss_empties"),
            "SwissTable::view" => Some("swiss_view"),
            "SwissTable::at_of_bit" => Some("swiss_at_of_bit"),
            "SwissTable::at" => Some("swiss_at"),
            "SwissTable::set" => Some("swiss_set"),
            "SwissTable::remove" => Some("swiss_remove"),
            "SwissTable::clear" => Some("swiss_clear"),
            "SwissTable::slot_lt_bit_of_has" => Some("slot_lt_bit_of_has"),
            "SwissTable::at_val_eq_get_or" => Some("at_val_eq_get_or"),
            "SwissTable::at_val_of_maps" => Some("at_val_of_maps"),
            "SwissTable::maps_of_has" => Some("maps_of_has"),
            "SwissTable::len_le_cap" => Some("swiss_len_le_cap"),
            "SwissTable::len_with_log_groups" => Some("swiss_len_with_log_groups"),
            "SwissTable::cap_with_log_groups" => Some("swiss_cap_with_log_groups"),
            "SwissTable::empties_with_log_groups" => Some("empties_with_log_groups"),
            "SwissTable::has_iff_Has" => Some("swiss_has_iff_Has"),
            "SwissTable::view_get_of_has" => Some("swiss_view_get_of_has"),
            "SwissTable::view_get_of_not_has" => Some("swiss_view_get_of_not_has"),
            "SwissTable::has_of_view_get_some" => Some("swiss_has_of_view_get_some"),
            "SwissTable::not_has_of_view_get_none" => Some("swiss_not_has_of_view_get_none"),
            "SwissTable::at_val_of_view_get_some" => Some("swiss_at_val_of_view_get_some"),
            "SwissTable::has_iff_of_view_eq" => Some("swiss_has_iff_of_view_eq"),
            "SwissTable::at_val_of_view_eq" => Some("swiss_at_val_of_view_eq"),
            "SwissTable::view_with_log_groups" => Some("swiss_view_with_log_groups"),
            "SwissTable::view_get_eq_of_sem" => Some("view_get_eq_of_sem"),
            "SwissTable::room_sem" => Some("room_sem"),
            "SwissTable::view_set" => Some("swiss_view_set"),
            "SwissTable::view_remove" => Some("swiss_view_remove"),
            "SwissTable::view_clear" => Some("swiss_view_clear"),
            "SwissTable::not_has_with_log_groups" => Some("swiss_not_has_with_log_groups"),
            "SwissTable::has_set_same" => Some("swiss_has_set_same"),
            "SwissTable::has_set_other" => Some("swiss_has_set_other"),
            "SwissTable::get_set_same" => Some("swiss_get_set_same"),
            "SwissTable::get_set_other" => Some("swiss_get_set_other"),
            "SwissTable::cap_set" => Some("swiss_cap_set"),
            "SwissTable::empties_set_ge" => Some("empties_set_ge"),
            "SwissTable::len_set_fresh" => Some("swiss_len_set_fresh"),
            "SwissTable::len_set_upd" => Some("swiss_len_set_upd"),
            "SwissTable::not_has_remove_same" => Some("swiss_not_has_remove_same"),
            "SwissTable::has_remove_other" => Some("swiss_has_remove_other"),
            "SwissTable::get_remove_other" => Some("swiss_get_remove_other"),
            "SwissTable::cap_remove" => Some("swiss_cap_remove"),
            "SwissTable::empties_remove_ge" => Some("empties_remove_ge"),
            "SwissTable::not_has_clear" => Some("swiss_not_has_clear"),
            "SwissTable::len_clear" => Some("swiss_len_clear"),
            "SwissTable::cap_clear" => Some("swiss_cap_clear"),
            "SwissTable::empties_clear" => Some("empties_clear"),
            _ => None,
        },
        _ => Some(port_name(name)),
    }
}

// Every unlisted legacy declaration retains its original name.
fn port_name(name: &str) -> &str {
    match name {
        "Node" => "GraphNode",
        "Array::to_list_exact" => "to_list_exact",
        "Fintype::all" => "all",
        "Fintype::any" => "any",
        "Fintype::card" => "card",
        "Fintype::enumerate" => "enumerate",
        "Fintype::find" => "finite_find",
        "Fintype::complete_of" => "complete_of",
        "Fintype::nodup_of" => "nodup_of",
        "Fintype::find_sound" => "find_sound",
        "Fintype::find_none" => "find_none",
        "Fintype::all_sound" => "all_sound",
        "Fintype::all_refute" => "all_refute",
        "Fintype::any_sound" => "any_sound",
        "Fintype::any_refute" => "any_refute",
        "Fintype::All" => "All",
        "Fintype::Any" => "Any",
        "Fintype::all_dec" => "all_dec",
        "Fintype::any_dec" => "any_dec",
        "Fintype::agree" => "agree",
        "Fintype::agree_sound" => "agree_sound",
        "Fintype::agree_refute" => "agree_refute",
        "Fintype::Agree" => "Agree",
        "Fintype::agree_dec" => "agree_dec",
        "Graph::bump" => "bump",
        "Graph::bump_checked" => "bump_checked",
        "Graph::bump_checked_by" => "bump_checked_by",
        "Graph::bump_checked_by_invalid" => "bump_checked_by_invalid",
        "Graph::bump_checked_by_valid" => "bump_checked_by_valid",
        "Graph::bump_checked_invalid" => "bump_checked_invalid",
        "Graph::bump_checked_shared" => "bump_checked_shared",
        "Graph::bump_checked_valid" => "bump_checked_valid",
        "Graph::bump_edge" => "bump_edge",
        "Graph::bump_follow" => "bump_follow",
        "Graph::bump_keeps" => "bump_keeps",
        "Graph::bump_shared" => "bump_shared",
        "Graph::edge" => "edge",
        "Graph::follow" => "follow",
        "Key::coded" => "coded",
        "Key::copies" => "copies",
        "Key::rec" => "rec",
        "Key::rep" => "rep",
        "Key::table" => "table",
        "List::len_u64" => "len_u64",
        "List::len_u64_le" => "len_u64_le",
        "List::len_u64_toNat" => "len_u64_toNat",
        "List::put_at" => "put_at",
        "List::len_put_at" => "len_put_at",
        "List::len_eq_put_at" => "len_eq_put_at",
        "List::put_at_eq_update" => "put_at_eq_update",
        "List::nth_put_at_same" => "nth_put_at_same",
        "List::nth_put_at_other" => "nth_put_at_other",
        "List::at_put_at_same" => "at_put_at_same",
        "List::at_put_at_other" => "at_put_at_other",
        "List::sum_map_put_at" => "sum_map_put_at",
        "List::all_bit_ext" => "all_bit_ext",
        "List::all_bit_pointwise" => "all_bit_pointwise",
        "List::annotate" => "annotate",
        "List::annotate_complete" => "annotate_complete",
        "List::annotate_cons" => "annotate_cons",
        "List::annotate_refused" => "annotate_refused",
        "List::annotate_success" => "annotate_success",
        "List::annotations" => "annotations",
        "List::any_bit_ext" => "any_bit_ext",
        "List::any_bit_pointwise" => "any_bit_pointwise",
        "List::count_ext" => "count_ext",
        "List::count_pointwise" => "count_pointwise",
        "List::filter_ext" => "filter_ext",
        "List::filter_pointwise" => "filter_pointwise",
        "List::find_ext" => "find_ext",
        "List::find_pointwise" => "find_pointwise",
        "List::foldl_ext" => "foldl_ext",
        "List::foldl_pointwise" => "foldl_pointwise",
        "List::foldr_ext" => "foldr_ext",
        "List::foldr_pointwise" => "foldr_pointwise",
        "List::map_ext" => "map_ext",
        "List::map_pointwise" => "map_pointwise",
        "List::split_by_ext" => "split_by_ext",
        "List::split_by_pointwise" => "split_by_pointwise",
        "List::update_ext" => "update_ext",
        "List::update_pointwise" => "update_pointwise",
        "Node::bumped" => "bumped",
        "Slot::clone_value" => "clone_value",
        "Slot::clone_value_eq" => "clone_value_eq",
        "Store::frees" => "frees",
        "Store::frees_inj" => "frees_inj",
        "Store::no_codec" => "no_codec",
        "Store::not_copy_bytes" => "not_copy_bytes",
        _ => name,
    }
}

fn coverage(file: &files::Source, ast: &heather_syntax_v2::Ast<'_>) -> usize {
    use std::collections::BTreeMap;
    let mut declarations = BTreeMap::new();
    for d in &ast.decls {
        let (header, kind) = match &d.kind.item {
            Item::Import(..) | Item::Register(..) => continue,
            Item::Theorem(h, ..) => (h, "theorem"),
            Item::Fn(h, ..) => (h, "fn"),
            Item::Inductive(h, ..) | Item::Struct(h, ..) => (h, "data"),
            Item::Axiom(..) => panic!("axiom in {}", file.name),
            _ => panic!("unexpected declaration in {}", file.name),
        };
        assert!(declarations.insert(ast[header.name.kind], kind).is_none());
    }
    let proofs = declarations.values().filter(|&&k| k == "theorem").count();
    let loc = file.text.lines().count();
    let count = declarations.len();
    // The shared inductive must precede support, which uses its constructors.
    // Partition list's legacy headers between the two modules exactly once.
    let core = file.name == "list_core";
    if core {
        assert_eq!(declarations, BTreeMap::from([("List", "data")]));
    }
    let owner = if core { "list" } else { file.name.as_str() };
    if matches!(file.name.as_str(), "support" | "entry") {
        eprintln!("{} {loc} LOC {count} decls {proofs} thms", file.name);
        return 0;
    }
    let path = Path::new(ROOT)
        .join("../../../../lib/std/data")
        .join(format!("{owner}.hthr"));
    let legacy = fs::read_to_string(path).unwrap();
    if file.name == "data" {
        // The facade contains only selective exports. Count matching module
        // imports separately so an empty declaration set earns no credit.
        let exports: Vec<_> = legacy
            .lines()
            .filter_map(|line| {
                line.strip_prefix("export ")?
                    .split_once("::")
                    .map(|(module, _)| module)
            })
            .collect();
        assert_eq!(exports.len(), 19);
        let reached: Vec<_> = exports
            .into_iter()
            .filter(|name| file.imports.iter().any(|import| import == name))
            .collect();
        assert_eq!(
            reached,
            [
                "list",
                "fintype",
                "bitset",
                "sorted_vec",
                "ring_buffer",
                "tree"
            ]
        );
        assert_eq!(count, 0);
        eprintln!("data {loc} LOC, 6/19 legacy modules imported directly");
        return 0;
    }
    // All named legacy declarations in these files begin in column zero.
    // Remove each match once. Added lemmas cannot fill an unmapped slot.
    let mut mapped = 0;
    let mut gaps = Vec::new();
    for (i, line) in legacy.lines().enumerate() {
        let header = ["evidence ", "spec ", "owned ", "csimp "]
            .iter()
            .find_map(|prefix| line.strip_prefix(prefix))
            .unwrap_or(line);
        let Some((tag, rest)) = header.split_once(' ') else {
            continue;
        };
        let kind = match tag {
            "fn" | "def" => "fn",
            "theorem" => "theorem",
            "class" | "record" | "inductive" => "data",
            _ => continue,
        };
        let name = rest
            .split(['(', '<', ' '])
            .next()
            .unwrap()
            .trim_end_matches(':');
        if owner == "list" && core != (name == "List") {
            continue;
        }
        let Some(port) = target(owner, name) else {
            gaps.push(i + 1);
            continue;
        };
        assert_eq!(
            declarations.remove(port),
            Some(kind),
            "{}: {name}",
            file.name
        );
        mapped += 1;
    }
    assert!(gaps.is_empty(), "unmapped headers in {}: {gaps:?}", file.name);
    eprintln!(
        "{} {} -> {loc} LOC {count} decls {proofs} thms {mapped} mapped",
        file.name,
        legacy.lines().count()
    );
    mapped
}

fn project(bench: bool) {
    let root = Path::new(ROOT);
    let entry = root.join("entry.hthr");
    let sources = files::discover(&entry, Some(root), fs::read_to_string(&entry).unwrap()).unwrap();
    let mut module = arena::Module::default();
    let mut decls = Vec::new();
    let mut mapped = 0;
    for file in sources {
        let mut ast = parse_file(&file.text);
        assert!(
            ast.errors.is_empty(),
            "{}: {:?}",
            file.name,
            ast.errors.first()
        );
        for bad in ["sorry", "defer", "unsafe"] {
            assert!(!file.text.contains(bad));
        }
        ast.roots.drain(..file.imports.len());
        mapped += coverage(&file, &ast);
        module
            .extend_with(&ast, |d| decls.push(d))
            .unwrap_or_else(|e| {
                panic!(
                    "{}",
                    files::diagnostic(&file.path.to_string_lossy(), &file.text, e.span, &e.message)
                )
            });
    }
    assert_eq!(mapped, 772);
    assert!(!decls.iter().any(|d| matches!(d, Decl::Axiom { .. })));
    let bytes = wire::encode(&decls).unwrap();
    let env = wire::replay(&bytes, wire::Limits::default()).unwrap();
    assert_eq!(env.len(), module.env().len());
    assert!((0..env.len() as u32).all(|i| !matches!(env.decl(i).unwrap().kind, Kind::Axiom)));
    eprintln!("{} globals {} bytes", env.len(), bytes.len());
    workloads(&module, &env, bench);
    let dir = std::env::temp_dir().join(format!("k1-full-data-{}-{bench}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("entry.k1w"), bytes).unwrap();
    let status = std::process::Command::new("bash")
        .arg("tests/support/full_data_cache.sh")
        .arg(ROOT)
        .arg(&dir)
        .arg(if bench { "bench" } else { "test" })
        .status()
        .unwrap();
    fs::remove_dir_all(dir).unwrap();
    assert!(status.success());
}

#[test]
fn full_data() {
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(|| project(false))
        .unwrap()
        .join()
        .unwrap();
}

const WORKLOADS: &[(&str, bool)] = &[
    ("lookup_hit", true),
    ("insert_hit", true),
    ("update_hit", true),
    ("membership", false),
    ("cardinality", true),
    ("combined_card", true),
    ("agreement", true),
    ("count_matches", true),
    ("finite_search", true),
    ("finite_all", true),
    ("shared_write", true),
    ("stale_write", false),
    ("mirror_size", true),
    ("annotation", true),
    ("word_length", true),
    ("small_wrap", true),
    ("dense_read", true),
    ("cloned", true),
    ("list_reverse", true),
    ("duplicate_image", true),
    ("bit_count", true),
    ("vector_search", true),
    ("ring_read", true),
    ("slot_reuse", true),
    ("table_set", true),
    ("table_delete", false),
    ("list_prefix_zip", true),
    ("list_equal_roundtrip", true),
    ("packed_boundary", true),
    ("table_scan_hit", true),
    ("table_scan_miss", true),
    ("table_walk", true),
    ("table_physical", true),
];

fn workloads(module: &arena::Module, env: &heather_k1::Env, bench: bool) {
    use heather_k1::Node::Const;
    let global = |name: &str| Const(module.lookup(name).unwrap(), vec![]).expr();
    for &(name, expected) in WORKLOADS {
        let call = global(name);
        let answer = global(if expected { "True" } else { "False" });
        let mut times = Vec::new();
        for round in 0..=if bench { 5 } else { 0 } {
            let start = std::time::Instant::now();
            let value = env
                .whnf(0, &call, 100_000_000)
                .unwrap_or_else(|err| panic!("{name}: {err:?}"));
            let elapsed = start.elapsed().as_nanos();
            assert_eq!(value, answer, "{name}");
            if round > 0 {
                times.push(elapsed);
            } else {
                eprintln!("{name}={expected} first ns {elapsed}");
            }
        }
        if bench {
            times.sort_unstable();
            eprintln!("{name} median ns {}", times[2]);
        }
    }
}

#[test]
#[ignore = "release cache, independent replay and K1 evaluation benchmark"]
fn full_data_bench() {
    std::thread::Builder::new()
        .stack_size(128 << 20)
        .spawn(|| project(true))
        .unwrap()
        .join()
        .unwrap();
}
