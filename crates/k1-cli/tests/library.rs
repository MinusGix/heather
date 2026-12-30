//! The whole library, checked by the small kernel too, one that shares no code
//! with the fast one (docs/trust-base.md).
use heather_k1::{Decl, wire};
use heather_k1_modules::{Build, Symbol, build_files, files, reference_where};
use std::{collections::{BTreeMap, BTreeSet}, fs, io::Write, path::{Path, PathBuf}, process::Command};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

fn binary() -> PathBuf { env!("CARGO_BIN_EXE_heather").into() }

fn collect(path: PathBuf, found: &mut Vec<PathBuf>) {
    if path.is_dir() {
        for entry in fs::read_dir(path).unwrap() { collect(entry.unwrap().path(), found) }
    } else if path.extension().is_some_and(|x| x == "hthr") { found.push(path) }
}

/// Every module under these paths, with what it imports.
fn build(paths: &[&str], skip: &[&str]) -> Build {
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

/// The proofs that the small kernel may leave unfinished, by name. They rest on
/// the fast kernel alone. unfinished/README.md says how to change a list.
struct List { path: PathBuf, reasons: BTreeMap<String, String>, names: BTreeSet<String> }

impl List {
    fn of(name: &str) -> Self {
        let path = Path::new(ROOT).join(format!("crates/k1-cli/tests/unfinished/{name}.txt"));
        let text = fs::read_to_string(&path).unwrap_or_default();
        let (reasons, names): (Vec<_>, Vec<_>) = text.lines().filter(|line| !line.is_empty()).partition(|line| line.starts_with('#'));
        let reasons = reasons.iter().map(|line| {
            let (area, why) = line.trim_start_matches(['#', ' ']).split_once(": ").unwrap_or_else(|| panic!("{path:?}: a reason is `# area: why`, not `{line}`"));
            (area.to_owned(), why.to_owned())
        }).collect();
        Self { path, reasons, names: names.into_iter().map(str::to_owned).collect() }
    }

    /// The closest area around this name that has a reason.
    fn area(&self, name: &str) -> Option<&str> {
        self.reasons.keys().rev().find(|area| name.strip_prefix(*area).is_some_and(|rest| rest.starts_with("::"))).map(String::as_str)
    }

    /// Each reason stands in front of the names of its area.
    fn write(&self) {
        let used: BTreeSet<_> = self.names.iter().filter_map(|name| self.area(name)).collect();
        let mut lines: BTreeMap<&str, String> = self.names.iter().map(|name| (name.as_str(), name.clone())).collect();
        lines.extend(self.reasons.iter().filter(|(area, _)| used.contains(area.as_str())).map(|(area, why)| (area.as_str(), format!("# {area}: {why}"))));
        fs::write(&self.path, lines.into_values().map(|line| line + "\n").collect::<String>()).unwrap();
    }
}

/// Whether a module such as `std::num::nat` is one of these, or below it.
fn below(module: &str, paths: &[&str]) -> bool {
    paths.iter().any(|path| module.strip_prefix(&path.replace('/', "::")).is_some_and(|rest| rest.is_empty() || rest.starts_with("::")))
}

/// Replay these modules. Each declaration has this many steps. What needs more,
/// or too deep a term, has to be on the list, if there is one. The modules that
/// were left out can still be here as imports. Their statements are checked
/// again, and their proofs in the group that they belong to.
fn replay(name: &str, build: &Build, skip: &[&str], steps: u64) {
    let linked = build.link(build.batches.iter().flatten().map(String::as_str)).unwrap();
    assert!(!linked.decls.iter().any(|d| matches!(d, Decl::Axiom { .. })), "{name} has an axiom");
    let mut list = List::of(name);
    // The list has what comes close to the limit too. So a proof isn't on it
    // today and off it tomorrow, when it takes a few steps more or less.
    let write = std::env::var_os("UNFINISHED").is_some() && list.path.exists();
    let steps = if write { steps / 5 * 4 } else { steps };
    // The limits are for files from elsewhere, and all of std is larger.
    let all = wire::Limits { nodes: u32::MAX, elements: u32::MAX, offsets: u32::MAX, declarations: u32::MAX, fuel: u64::MAX };
    let decls = wire::decode_within(&wire::encode(&linked.decls).unwrap(), all).unwrap();
    let report = reference_where(&decls, steps, |slot| !below(&linked.symbols[slot as usize].module, skip))
        .unwrap_or_else(|(i, e)| panic!("{name}: the small kernel refuses declaration {}: {e:?}", i + 1));
    assert_eq!((report.entries, report.axioms), (linked.symbols.len(), 0));
    // An instance without a name has a number, which changes with each declaration
    // that is written above it. So all of a module stand on one line.
    let named = |s: &Symbol| format!("{}::{}", s.module, if s.name.starts_with("$instance") { "$instance" } else { s.name.as_str() });
    let all: BTreeSet<_> = linked.symbols.iter().map(named).collect();
    let unfinished: BTreeSet<_> = report.unfinished.iter().map(|&id| &linked.symbols[id as usize])
        .filter(|s| !below(&s.module, skip)).map(named).collect();
    let new: Vec<_> = unfinished.difference(&list.names).cloned().collect();
    let (absent, there): (Vec<_>, Vec<_>) = list.names.iter().partition(|name| !all.contains(*name));
    let done = there.iter().filter(|name| !unfinished.contains(**name)).count();
    let counts = format!("{name}: {} declarations, {} unfinished of {} on the list, {} new, {} that don't exist any more",
        linked.decls.len() - report.left_out, unfinished.len(), list.names.len(), new.len(), absent.len());
    eprintln!("{counts}");
    let how = format!("UNFINISHED=write scripts/test -p heather-k1-cli --test library {name}");
    if write {
        list.names = unfinished;
        list.write();
    } else {
        // `eprintln` would be hidden for a test that passes.
        if !absent.is_empty() || done * 10 > there.len() { std::io::stderr().write_all(format!("== {counts}. `{how}` tidies up ==\n").as_bytes()).unwrap(); }
        let advice = if list.path.exists() { format!("If it has to be so, or they are new, run `{how}`. The commit says why") }
            else { "Nothing else here is unfinished, so there is no list for it".into() };
        assert!(new.is_empty(), "{name}: the small kernel doesn't finish these in {steps} steps:\n  {}\nDid your change make them more expensive? {advice}.", new.join("\n  "));
    }
    let unexplained: Vec<_> = list.names.iter().filter(|name| list.area(name).is_none()).map(String::as_str).collect();
    assert!(unexplained.is_empty(), "{:?} has no reason for these. Write a line `# area: why` for their module:\n  {}", list.path, unexplained.join("\n  "));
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
        P3109::encode_decode P3109::decode_encode series_enclose_auto_has Round::signed_correct Round::at_correct \
        Round::real_correct Round::quot_correct Round::rat_correct fproject_correct P3109::add_projects P3109::mul_projects \
        P3109::fma_projects P3109::div_projects"),
    ("cost", "std::cost", "merge_sort_comparisons perm_merge_sort sorted_merge_sort stable_merge_sort merge_sort_is_sort \
        lower_bound_finds lower_bound_rounds search_needs lower_bound_is_halves lower_bound_as_in_nat push_all_copies count_to_flips number_count_to \
        euclid_rounds UnionFind::find_in_log2_steps Weighted::choose_cost Recurrence::top_heavy Recurrence::balanced Recurrence::bottom_heavy \
        OrderedField::harmonic_le_log2 Int::square_not_n_log2 Loop::watched_result Loop::round_count_is"),
    ("category", "std::category", "op_op Adjunction::recover_unit HomAdj::recover_forth interchange IsPullback::cancel_right Iso::inverse_unique \
        Groupoid::functor_preserves_inverse BZ2::loop_ne_refl Path::assoc Yoneda::fully_faithful Yoneda::eta Yoneda::beta \
        Yoneda::natural_obj Yoneda::natural_functor HSetoid::curry_adjunction Product::associativity IsPullback::pasting \
        ListMonad::join_assoc OptionMonad::join_assoc NatCat::comp_example"),
    ("std", "std::data", "XorFilter::no_false_negatives SortedVec::has_iff_mem SortedVec::mem_insert SortedVec::mem_remove Index::followed UnionFind::find_is_root UnionFind::find_compress_valid UnionFind::union_parents \
        EGraph::close_agrees EGraph::preview_spec ESearch::winner_minimum ESession::advance_exact IncrementalCC::undo_restore IncrementalCC::close_connected_sound \
        IncrementalCC::rollback_close FenwickTree::prefix_add FenwickTree::prefix_of nth_window nth_put_window SegTree::lookup_modify_other SegTree::query_modify SummaryMap::get_insert \
        SummaryMap::get_remove SummaryMap::to_map_insert SummaryMap::to_map_remove SummaryMap::depth_bound SummaryMap::mem_overlapping SummaryMap::overlaps_iff \
        BitTree::has_insert BitTree::has_remove BitTree::next_ge_first BitTree::prev_le_last Eytzinger::in_order_of Eytzinger::at_least_eq Eytzinger::has_iff \
        TrieMap::ext TrieMap::to_map_insert TrieMap::to_map_merge TrieMap::to_map_intersect TrieMap::to_map_difference \
        TrieMap::get_starting_with TrieMap::longest_is_longest \
        MinHeap::items_rest MinHeap::first_least MinHeap::in_order_of PriorityQueue::get_insert PriorityQueue::first_least \
        PriorityQueue::get_first SummaryMap::first_least Deque::to_list_pop_front Deque::to_list_pop_back \
        UnionFind::union_joins Equalities::explain_walks Equalities::explain_given Equalities::walk_equal Equalities::equal_values BacktrackUnionFind::undo \
        Equalities::add_joins Equalities::given_equal ClassValues::get_equal ClassValues::get_join Constraints::stays_apart \
        Constraints::keep_apart_conflict Constraints::join_conflict IncrementalCC::close_iff IncrementalCC::indexed Follows::values CCRun::undone \
        SlotMap::retain_some SlotMap::remove_other SlotMap::alloc_other \
        RobinHoodMap::get_some_iff FiniteSets::image_union SetTree::image_composition SetTree::of_list_image Span::minus_has"),
    ("std", "std::graph", "Weighted::get_distances Weighted::no_distance Weighted::spanning_forest_spans \
        Weighted::spanning_forest_no_circles Weighted::spanning_forest_least Weighted::spanning_forest_size Weighted::way_iff"),
    ("std", "std::sys", "Store::key_laws Store::keys_apart Store::parts_apart verify_reg_iff regalloc_apart regalloc_ranges no_spill spills_only_if_needed"),
    ("std", "std::text", "Utf8::decode_iff Utf8::encode_injective Utf8::valid_iff Utf8::valid_up_to_is Regex::utf8_string \
        List::distance_way List::distance_least List::distance_symm List::distance_triangle List::distance_end EditRow::distance_is"),
];

/// One run of the small kernel. It checks the proofs in `modules`, but for those
/// in `others`, which are another group's. So no proof is checked twice.
struct Group { name: &'static str, modules: &'static [&'static str], others: &'static [&'static str], steps: u64 }

const ALL_STEPS: u64 = 100_000_000;

const GROUPS: &[Group] = &[
    // The loops of `std/core` know words, whose proofs are with the rest of `std`.
    Group { name: "mathematics", modules: &["std/algebra", "std/analysis", "std/codata", "std/core", "std/float", "std/num", "std/order", "std/topology"], others: &["std/data"], steps: ALL_STEPS },
    // Its records carry the proofs of their laws, which the small kernel checks
    // one record after another. So this runs beside the rest.
    Group { name: "category", modules: &["std/category"], others: &[MATHEMATICS], steps: ALL_STEPS },
    Group { name: "cost", modules: &["std/cost"], others: &[MATHEMATICS, "std/cost/native", "std/data", "std/finite", "std/graph"], steps: 20_000_000 },
    Group { name: "k1", modules: &["k1"], others: &[MATHEMATICS], steps: ALL_STEPS },
    // Proofs about words rely on the arithmetic of the fast kernel, and the small
    // one counts in unary. A few steps are enough to tell which they are.
    Group { name: "std", modules: &["std"], others: &[MATHEMATICS, "std/category", "std/cost"], steps: 5_000_000 },
];
const MATHEMATICS: &str = "mathematics";

/// About the code that the compiler makes. The small kernel doesn't check
/// `lib/native` either.
const NOWHERE: &[&str] = &["std/cost/native"];

impl Group {
    /// `others`, with the modules of a group in place of its name.
    fn others(&self) -> Vec<&'static str> {
        self.others.iter().flat_map(|other| match GROUPS.iter().find(|group| group.name == *other) {
            Some(group) => group.modules.to_vec(),
            None => vec![*other],
        }).collect()
    }
}

fn check(name: &str) {
    let group = GROUPS.iter().find(|group| group.name == name).unwrap();
    let others = group.others();
    heather_k1::nesting::deep(|| {
        let build = build(group.modules, &others);
        for (_, area, names) in RESULTS.iter().filter(|(group, ..)| *group == name) {
            let proved: BTreeSet<_> = build.modules.iter().filter(|(module, _)| module.starts_with(area))
                .flat_map(|(_, module)| module.declarations()).filter(|d| d.proof.is_some()).map(|d| d.name.as_str()).collect();
            let missing: Vec<_> = names.split_whitespace().filter(|name| !proved.contains(name)).collect();
            assert!(missing.is_empty(), "{area} no longer proves {missing:?}");
        }
        replay(name, &build, &others, group.steps);
    })
}

#[test]
fn mathematics_in_the_small_kernel() { check("mathematics") }

#[test]
fn category_theory_in_the_small_kernel() { check("category") }

#[test]
fn costs_in_the_small_kernel() { check("cost") }

#[test]
fn heather_in_heather_in_the_small_kernel() { check("k1") }

#[test]
fn the_rest_of_std_in_the_small_kernel() { check("std") }

#[test]
fn each_module_belongs_to_one_group() {
    let lib = Path::new(ROOT).join("lib");
    let mut files = vec![];
    for area in ["std", "k1"] { collect(lib.join(area), &mut files) }
    assert!(!files.is_empty());
    for file in files {
        let module = file.strip_prefix(&lib).unwrap().with_extension("").to_str().unwrap().replace('/', "::");
        let groups: Vec<_> = GROUPS.iter().filter(|group| below(&module, group.modules) && !below(&module, &group.others())).map(|group| group.name).collect();
        assert_eq!(groups.len(), usize::from(!below(&module, NOWHERE)), "{module} is checked in {groups:?}");
    }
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

/// The ELF64 object/executable/archive specifications, writer-round-trip proofs, and
/// C99/System V AMD64 ABI layout and classification proofs, checked in the small
/// kernel with zero unfinished declarations.
#[test]
fn elf_format_in_the_small_kernel() {
    heather_k1::nesting::deep(|| {
        let modules = [
            "native/elf/note",
            "native/elf/parse",
            "native/elf/bridge",
            "native/object/constants",
            "native/object/format",
            "native/object/write",
            "native/executable/format",
            "native/archive/format",
            "native/archive/write",
            "native/c_abi/types",
            "native/c_abi/layout",
            "native/c_abi/sysv",
            "native/c_abi/rust",
        ];
        let build = build(&modules, &[]);
        for (area, names) in [
            ("native::elf::note", "Elf::Note::write_note_len Elf::Note::write_notes_len Elf::Note::read_write_note Elf::Note::read_write_notes"),
            ("native::elf::parse", "Elf::Raw::parse_elf_phdr_count Elf::Raw::parse_elf_shdr_count Elf::Raw::parse_elf_phdrs_valid Elf::Raw::parse_elf_shdrs_valid Elf::Raw::parse_write_header Elf::Raw::parse_write_sym Elf::Raw::parse_write_rela Elf::Raw::parse_write_dyn Elf::Raw::parse_symtab_len Elf::Raw::parse_rela_len Elf::Raw::parse_dynamic_section_len Elf::Raw::parse_dynamic_segment_len Elf::Raw::parse_symtab_shndx_len Elf::Raw::parse_section_group_len"),
            ("native::elf::bridge", "Elf::read_eq_parse_elf_linkable Elf::read_for_eq_parse_elf_linkable Elf::read_program_eq_parse_elf_startable Elf::read_program_for_eq_parse_elf_startable Elf::read_pie_program_eq_parse_elf_pie_startable Elf::read_pie_program_for_eq_parse_elf_pie_startable Elf::object_for_parse_elf Elf::object_extended_parse_elf Elf::object_extended_for_parse_elf Elf::object_with_extras_parse_elf Elf::object_with_extras_for_parse_elf Elf::written_file_for_parse_elf Elf::separated_file_parse_elf Elf::separated_file_for_parse_elf Elf::separated_file_with_notes_parse_elf Elf::separated_file_with_notes_for_parse_elf Elf::pie_file_parse_elf Elf::pie_file_for_parse_elf Elf::pie_file_with_notes_parse_elf Elf::pie_file_with_notes_for_parse_elf"),
            ("native::object::constants", "Elf::Arch::x86_64_valid Elf::Arch::aarch64_valid Elf::Arch::aarch64_16k_valid Elf::Arch::aarch64_4k_valid Elf::Arch::riscv64_valid Elf::Arch::riscv64_lp64d_valid"),
            ("native::object::format", "Elf::rela_kind_of_for_code"),
            ("native::object::write", "Elf::object_reads Elf::object_reads_for Elf::object_extended_reads Elf::object_extended_reads_for Elf::object_with_extras_reads Elf::object_with_extras_reads_for"),
            ("native::executable::format", "Elf::written_reads Elf::written_reads_for Elf::program_reads Elf::program_reads_for Elf::separated_reads Elf::separated_reads_for Elf::separated_program_reads Elf::separated_program_reads_for Elf::pie_reads Elf::pie_reads_for Elf::separated_with_notes_reads Elf::separated_with_notes_reads_for Elf::pie_with_notes_reads Elf::pie_with_notes_reads_for"),
            ("native::archive::write", "Native::Archive::archive_reads Native::Archive::elf_archive_symtab_sound"),
            ("native::c_abi::layout", "Native::CAbi::padded_pair_layout Native::CAbi::buffer_result_layout Native::CAbi::tagged_union_layout"),
            ("native::c_abi::sysv", "Native::CAbi::padded_pair_sysv_return Native::CAbi::lower_params_eq_system_v_prefix"),
            ("native::c_abi::rust", "Native::CAbi::Rust::rust_link_symbol_eq_c Native::CAbi::Rust::rust_layout_eq_c Native::CAbi::Rust::rust_sysv_eq_c Native::CAbi::Rust::rust_enum_tag_eq_c Native::CAbi::Rust::rust_decl_of_c_sound"),
        ] {
            let proved: BTreeSet<_> = build.modules.iter().filter(|(module, _)| module.as_str() == area)
                .flat_map(|(_, module)| module.declarations()).filter(|d| d.proof.is_some()).map(|d| d.name.as_str()).collect();
            let missing: Vec<_> = names.split_whitespace().filter(|name| !proved.contains(name)).collect();
            assert!(missing.is_empty(), "{area} no longer proves {missing:?}");
        }
        replay("elf", &build, &["std"], ALL_STEPS);
    })
}
