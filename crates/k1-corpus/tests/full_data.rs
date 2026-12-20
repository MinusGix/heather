#![forbid(unsafe_code)]

#[path = "support/arena.rs"]
pub mod arena;
#[path = "../../k1-modules/src/files.rs"]
mod files;

use heather_k1::{Decl, Kind, wire};
use heather_syntax_v2::{Item, parse_file};
use std::{fs, path::Path};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/full/data");

// Partial ports use a per-file allowlist. In particular, owned swiss_has
// is distinct from SwissTable::has even though the latter maps to swiss_has.
fn target<'a>(file: &str, name: &'a str) -> Option<&'a str> {
    match file {
        "list" => match name {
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
            "List::len_nil" => Some("len_nil"),
            "List::len_cons" => Some("len_cons"),
            "List::len_append" => Some("len_append"),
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
            "List::count_nil" => Some("count_nil"),
            "List::count_eq_len_filter" => Some("count_eq_len_filter"),
            "List::replicate" => Some("replicate"),
            "List::len_replicate" => Some("len_replicate"),
            "not_mem_nil" => Some("not_mem_nil"),
            "mem_head" => Some("mem_head"),
            "List::mem_cons" => Some("mem_cons"),
            "List::mem_append_l" => Some("mem_append_l"),
            "List::mem_append_r" => Some("mem_append_r"),
            "List::mem_map" => Some("mem_map"),
            "List::head" => Some("head"),
            "List::nth_map" => Some("nth_map"),
            "List::nth_map_some" => Some("nth_map_some"),
            "List::head_or" => Some("head_or"),
            "List::nil_ne_cons" => Some("nil_ne_cons"),
            "List::cons_ne_nil" => Some("cons_ne_nil"),
            "List::sum_map_nil" => Some("sum_map_nil"),
            "List::sum_map_cons" => Some("sum_map_cons"),
            "List::sum_map_append" => Some("sum_map_append"),
            "List::sum_map_swap_ends" => Some("sum_map_swap_ends"),
            "List::find_sound" => Some("list_find_sound"),
            "List::find_none" => Some("list_find_none"),
            "List::collision" => Some("collision"),
            "List::collision_sound" => Some("collision_sound"),
            "List::append_nil_parts" => Some("append_nil_parts"),
            "List::Pairwise" => Some("Pairwise"),
            "List::pairwise_nil" => Some("pairwise_nil"),
            "List::pairwise_cons" => Some("pairwise_cons"),
            "List::pairwise_mono" => Some("pairwise_mono"),
            "List::pairwise_nodup" => Some("pairwise_nodup"),
            _ => None,
        },
        "fintype_card" => match name {
            "Fintype::card_option" => Some("card_option"),
            "Fintype::card_pair" => Some("card_pair"),
            "Fintype::card_or" => Some("card_or"),
            "Fintype::card_fin" => Some("card_fin"),
            "Fintype::collision" => Some("finite_collision"),
            "Fintype::collision_sound" => Some("finite_collision_sound"),
            _ => None,
        },
        "bitset" => match name {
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
            "BitSet::has_empty" => Some("bit_has_empty"),
            "BitSet::not_has_empty" => Some("bit_not_has_empty"),
            "BitSet::not_has_clear" => Some("bit_not_has_clear"),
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
            _ => None,
        },
        "ring_buffer" => match name {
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
            "list_nth_of_at_sq" => Some("list_nth_of_at_sq"),
            "half2" => Some("half2"),
            "bsearch_fuel" => Some("bsearch_fuel"),
            "LowerBoundSpec" => Some("LowerBoundSpec"),
            "sorted_insert" => Some("sorted_insert"),
            "all_gt_sorted_insert" => Some("all_gt_sorted_insert"),
            "sorted_insert_sorted" => Some("sorted_insert_sorted"),
            "sorted_remove" => Some("sorted_remove"),
            "all_gt_sorted_remove" => Some("all_gt_sorted_remove"),
            "sorted_remove_sorted" => Some("sorted_remove_sorted"),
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
            "count_occ_clear" => Some("count_occ_clear"),
            "nth_snoc_here" => Some("nth_snoc_here"),
            "nth_past_none" => Some("nth_past_none"),
            "SlotMap" => Some("SlotMap"),
            "SlotMap::empty" => Some("slot_empty"),
            "SlotMap::len" => Some("slot_len"),
            "SlotMap::Has" => Some("slot_Has"),
            "SlotMap::Stale" => Some("slot_Stale"),
            "SlotEntry::occ_inj_gen" => Some("slot_occ_inj_gen"),
            "SlotEntry::occ_inj_val" => Some("slot_occ_inj_val"),
            "SlotMap::at" => Some("slot_at"),
            "SlotMap::at_val_of_nth" => Some("slot_at_val_of_nth"),
            "SlotMap::nth_of_at_val" => Some("slot_nth_of_at_val"),
            "SlotMap::alloc" => Some("slot_alloc"),
            "SlotMap::remove" => Some("slot_remove"),
            "SlotMap::clear" => Some("slot_clear"),
            "SlotMap::not_has_empty" => Some("slot_not_has_empty"),
            "SlotMap::len_empty" => Some("slot_len_empty"),
            "SlotMap::len_clear" => Some("slot_len_clear"),
            "SlotMap::len_alloc" => Some("slot_len_alloc"),
            "SlotMap::alloc_nth_fresh" => Some("slot_alloc_nth_fresh"),
            "SlotMap::has_alloc_fresh" => Some("slot_has_alloc_fresh"),
            "SlotMap::get_alloc_fresh" => Some("slot_get_alloc_fresh"),
            "SlotMap::stale_not_has" => Some("slot_stale_not_has"),
            _ => None,
        },
        "swiss_table" => match name {
            "SwissEntry" => Some("SwissEntry"),
            "SwissTable" => Some("SwissTable"),
            "SwissTable::with_log_groups" => Some("swiss_with_log_groups"),
            "SwissTable::Has" => Some("SwissHas"),
            "SwissTable::has" => Some("swiss_has"),
            "SwissTable::len" => Some("swiss_len"),
            "SwissTable::cap" => Some("swiss_cap"),
            "SwissTable::at" => Some("swiss_at"),
            "SwissTable::set" => Some("swiss_set"),
            "SwissTable::remove" => Some("swiss_remove"),
            "SwissTable::clear" => Some("swiss_clear"),
            "SwissTable::len_le_cap" => Some("swiss_len_le_cap"),
            "SwissTable::len_with_log_groups" => Some("swiss_len_with_log_groups"),
            "SwissTable::cap_with_log_groups" => Some("swiss_cap_with_log_groups"),
            "SwissTable::view_get_of_has" => Some("swiss_view_get_of_has"),
            "SwissTable::view_get_of_not_has" => Some("swiss_view_get_of_not_has"),
            "SwissTable::has_of_view_get_some" => Some("swiss_has_of_view_get_some"),
            "SwissTable::not_has_of_view_get_none" => Some("swiss_not_has_of_view_get_none"),
            "SwissTable::at_val_of_view_get_some" => Some("swiss_at_val_of_view_get_some"),
            "SwissTable::has_iff_of_view_eq" => Some("swiss_has_iff_of_view_eq"),
            "SwissTable::at_val_of_view_eq" => Some("swiss_at_val_of_view_eq"),
            "SwissTable::view_with_log_groups" => Some("swiss_view_with_log_groups"),
            "SwissTable::view_set" => Some("swiss_view_set"),
            "SwissTable::view_remove" => Some("swiss_view_remove"),
            "SwissTable::view_clear" => Some("swiss_view_clear"),
            "SwissTable::not_has_with_log_groups" => Some("swiss_not_has_with_log_groups"),
            "SwissTable::has_set_same" => Some("swiss_has_set_same"),
            "SwissTable::has_set_other" => Some("swiss_has_set_other"),
            "SwissTable::get_set_same" => Some("swiss_get_set_same"),
            "SwissTable::get_set_other" => Some("swiss_get_set_other"),
            "SwissTable::cap_set" => Some("swiss_cap_set"),
            "SwissTable::len_set_fresh" => Some("swiss_len_set_fresh"),
            "SwissTable::len_set_upd" => Some("swiss_len_set_upd"),
            "SwissTable::not_has_remove_same" => Some("swiss_not_has_remove_same"),
            "SwissTable::has_remove_other" => Some("swiss_has_remove_other"),
            "SwissTable::get_remove_other" => Some("swiss_get_remove_other"),
            "SwissTable::cap_remove" => Some("swiss_cap_remove"),
            "SwissTable::not_has_clear" => Some("swiss_not_has_clear"),
            "SwissTable::len_clear" => Some("swiss_len_clear"),
            "SwissTable::cap_clear" => Some("swiss_cap_clear"),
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
    if matches!(file.name.as_str(), "support" | "entry") {
        eprintln!("{} {loc} LOC {count} decls {proofs} thms", file.name);
        return 0;
    }
    let path = Path::new(ROOT)
        .join("../../../../lib/std/data")
        .join(format!("{}.hthr", file.name));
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
        let Some(port) = target(&file.name, name) else {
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
    let expected: &[usize] = match file.name.as_str() {
        "list" => &[
            11, 92, 113, 229, 236, 247, 251, 256, 271, 280, 289, 293, 304, 309, 316, 318, 322, 336,
            351, 360, 369, 381, 398, 411, 420, 430, 440, 450, 462, 472, 474, 477, 487, 495, 510,
            520, 534, 541, 545, 555, 567, 586, 600, 611, 618, 620, 645, 651, 658, 665, 685, 692,
            702, 709, 720, 727, 734, 744, 756, 768, 783, 800, 831, 846, 864, 881, 892, 905, 918,
            928, 951, 958, 972, 979, 989, 1002, 1014, 1024, 1044, 1054, 1065, 1076, 1089, 1094,
            1106, 1133, 1140, 1150, 1161, 1175, 1186, 1197, 1209, 1220, 1229, 1246, 1248, 1252,
            1271, 1277, 1281, 1288, 1292, 1318, 1328, 1367, 1375, 1392, 1395, 1406, 1416, 1428,
            1444, 1446, 1450, 1461, 1467, 1471, 1476, 1488, 1503, 1517, 1532, 1538, 1543, 1548,
            1563, 1575, 1586, 1613, 1629, 1634, 1648, 1666, 1670, 1674, 1689, 1703, 1717, 1735,
            1742, 1752, 1754, 1765, 1769, 1775, 1779, 1786, 1790, 1794, 1798, 1804, 1810, 1818,
            1824, 1832, 1864, 1868, 1881, 1895, 1914, 1918, 1926, 1939, 1954, 1968, 2043, 2062,
            2079, 2096, 2111, 2125,
        ],
        "fintype_card" => &[29, 34, 39, 46, 52, 59, 66, 96],
        "bitset" => &[
            32, 42, 46, 57, 68, 79, 89, 100, 120, 124, 137, 142, 152, 164, 169, 179, 189, 199, 205,
            210, 215, 284, 301, 437, 473, 484, 490, 523,
        ],
        "ring_buffer" => &[33, 40, 43, 46, 54, 74, 79, 116, 128, 139, 148, 160],
        "sorted_vec" => &[
            66, 77, 95, 118, 129, 157, 197, 207, 251, 264, 295, 309, 374, 381, 389, 398, 407, 417,
            478, 489, 493, 498, 505,
        ],
        "slot_map" => &[
            91, 98, 114, 138, 152, 194, 271, 316, 352, 381, 404, 417, 447, 464, 469, 526, 532, 551,
            567, 584, 592, 596, 633, 643, 649, 663, 691, 710, 719, 724, 755, 760, 783, 792, 797,
        ],
        "swiss_table" => &[
            63, 70, 91, 124, 150, 157, 171, 215, 245, 267, 279, 280, 281, 284, 290, 296, 302, 327,
            333, 339, 349, 354, 359, 378, 379, 383, 384, 385, 386, 388, 395, 400, 404, 409, 410,
            412, 419, 420, 422, 423, 425, 429, 433, 437, 441, 443, 452, 456, 463, 500, 507, 514,
            523, 527, 532, 549, 559, 583, 598, 603, 609, 618, 631, 645, 669, 689, 754, 763, 802,
            812, 837, 843, 855, 867, 883, 890, 924, 953, 972, 988, 1002, 1025, 1053, 1083, 1101,
            1110, 1115, 1123, 1201, 1213, 1228, 1254, 1272, 1282, 1291, 1297, 1304, 1310, 1316,
            1328, 1335, 1339, 1345, 1369, 1386, 1393, 1409, 1425, 1437, 1491, 1492, 1494, 1506,
            1513, 1517, 1545, 1585, 1586, 1588, 1600, 1609, 1660, 1689, 1693, 1705, 1741, 1747,
            1778, 1810, 1835, 1839, 1847, 1915, 1925, 1937, 1948, 1985, 1996, 2084, 2122, 2250,
            2313, 2335,
        ],
        _ => &[],
    };
    assert_eq!(gaps, expected, "unmapped headers in {}", file.name);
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
        for bad in ["sorry", "defer"] {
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
    assert_eq!(mapped, 351);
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
