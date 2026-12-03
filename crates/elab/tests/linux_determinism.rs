use std::sync::{Arc, OnceLock};

use heather_elab::{ModuleDelta, ModuleDependencyIdentity, SemanticImage};

use crate::read_loop_fixture::checker;

// The run is the run (docs/native/fetched-step-determinism-design.md): every step
// form reads back from the front of its bytes, so a step is a function of
// the defined state and none runs at a SYSCALL; a claimed run is then every
// run that got the same answers from Linux.
const FORMS: &str = include_str!("../../../lib/std/arch/x86_64/x86_64_step_forms.hthr");
const DETERMINISM: &str = include_str!("../../../lib/std/os/linux/linux_x86_64_determinism.hthr");

struct FormsFixture {
    verdicts: Arc<heather_cache::Cache>,
    library: SemanticImage,
    forms_delta: ModuleDelta,
    forms_image: SemanticImage,
}

fn forms_base() -> &'static FormsFixture {
    static FORMS_BASE: OnceLock<FormsFixture> = OnceLock::new();
    FORMS_BASE.get_or_init(|| {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let decl_cache = heather_cache::shared_store(&root, heather_cache::DECL_CACHE);
        let (store, rejected) = heather_cache::Cache::open(decl_cache.clone());
        if let Some(msg) = rejected.as_ref().and_then(|r| r.message()) {
            eprintln!("decl-cache: {msg}");
        }
        let store = Arc::new(store);
        let mut elab = checker();
        elab.set_gate(Arc::clone(&store) as Arc<dyn heather_elab::gate::KernelGate>);
        let library = elab.semantic_image();
        let forms_delta = elab
            .elab_module_delta("x86_64_step_forms", FORMS, ModuleDependencyIdentity::default())
            .expect("x86_64_step_forms");
        let forms_image = elab.semantic_image();
        if let Err(err) = store.save() {
            eprintln!("decl-cache: could not write {}: {err}", decl_cache.display());
        }
        // Fork into an in-memory verdict cache so mutation controls never save
        // mutated verdicts to disk while still reusing unchanged prefix hits.
        let verdicts = Arc::new(store.fork());
        FormsFixture { verdicts, library, forms_delta, forms_image }
    })
}

fn determinism_delta() -> &'static ModuleDelta {
    static DET_DELTA: OnceLock<ModuleDelta> = OnceLock::new();
    DET_DELTA.get_or_init(|| {
        let fx = forms_base();
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let decl_cache = heather_cache::shared_store(&root, heather_cache::DECL_CACHE);
        let (store, _) = heather_cache::Cache::open(decl_cache.clone());
        let store = Arc::new(store);
        let mut elab = fx.forms_image.elaborator();
        elab.set_gate(Arc::clone(&store) as Arc<dyn heather_elab::gate::KernelGate>);
        let delta = elab
            .elab_module_delta(
                "linux_x86_64_determinism",
                DETERMINISM,
                ModuleDependencyIdentity::default(),
            )
            .expect("linux_x86_64_determinism");
        if let Err(err) = store.save() {
            eprintln!("decl-cache: could not write {}: {err}", decl_cache.display());
        }
        delta
    })
}

fn assert_forms_refused(name: &str, from: &str, to: &str) {
    let fx = forms_base();
    let bad = FORMS.replacen(from, to, 1);
    assert_ne!(bad, FORMS, "{name}");
    let mut elab = fx.library.elaborator();
    elab.set_kernel_workers(1);
    elab.set_gate(Arc::clone(&fx.verdicts) as Arc<dyn heather_elab::gate::KernelGate>);
    let error = elab
        .elab_module_source_from("x86_64_step_forms", &bad, &fx.forms_delta)
        .expect_err(name)
        .render(&bad);
    assert!(!error.contains("unbound") && !error.contains("ambiguous"), "{name}: {error}");
}

fn assert_determinism_refused(name: &str, from: &str, to: &str) {
    let fx = forms_base();
    let det_delta = determinism_delta();
    let bad = DETERMINISM.replacen(from, to, 1);
    assert_ne!(bad, DETERMINISM, "{name}");
    let mut elab = fx.forms_image.elaborator();
    elab.set_kernel_workers(1);
    elab.set_gate(Arc::clone(&fx.verdicts) as Arc<dyn heather_elab::gate::KernelGate>);
    let error = elab
        .elab_module_source_from("linux_x86_64_determinism", &bad, det_delta)
        .expect_err(name)
        .render(&bad);
    assert!(!error.contains("unbound") && !error.contains("ambiguous"), "{name}: {error}");
}

#[test]
fn claimed_runs_are_every_run() {
    let _ = determinism_delta();
}

// Each change is refused where it is wrong, not by a missing name: a decoder
// that reads ADD as SUB, takes a store for a register form, drops an ADD's
// immediate, looks for SYSCALL at another opcode, or reads a byte store's
// opcode as the word store's, or misses the word load's opcode, or reads no
// frame slot, looks for RET at another opcode, or reads CALL as a jump, is
// not complete on the forms; a run in which a failed read or stat may leave more
// junk than Linux may (`LinuxLeaves`), or whose answers are compared by kind
// alone, is not the claimed run.

#[test]
fn refuses_add_read_as_sub() {
    assert_forms_refused(
        "add_read_as_sub",
        "Inl(_) => emitted_form(AddRR(rm, reg)),",
        "Inl(_) => emitted_form(SubRR(rm, reg)),",
    );
}

#[test]
fn refuses_store_read_as_register() {
    assert_forms_refused(
        "store_read_as_register",
        "Cons(modrm, tail) => match byte_bit7(modrm) {",
        "Cons(modrm, tail) => match !byte_bit7(modrm) {",
    );
}

#[test]
fn refuses_immediate_dropped() {
    assert_forms_refused(
        "immediate_dropped",
        "False => emitted_form(AddRI8(rm, b0)),",
        "False => emitted_form(AddRI8(rm, BitVec::ofNat(0))),",
    );
}

#[test]
fn refuses_syscall_elsewhere() {
    assert_forms_refused(
        "syscall_elsewhere",
        "match opcode.eq_dec(BitVec::ofNat(0x05)) {",
        "match opcode.eq_dec(BitVec::ofNat(0x06)) {",
    );
}

#[test]
fn refuses_byte_store_read_as_word() {
    assert_forms_refused(
        "byte_store_read_as_word",
        "match opcode.eq_dec(BitVec::ofNat(0x88)) {",
        "match opcode.eq_dec(BitVec::ofNat(0x89)) {",
    );
}

#[test]
fn refuses_word_load_read_as_store() {
    assert_forms_refused(
        "word_load_read_as_store",
        "match opcode.eq_dec(BitVec::ofNat(0x8b)) {",
        "match opcode.eq_dec(BitVec::ofNat(0x8a)) {",
    );
}

#[test]
fn refuses_slot_unread() {
    assert_forms_refused(
        "slot_unread",
        "True => decode_slot_form(rex, opcode, modrm, tail),",
        "True => None,",
    );
}

#[test]
fn refuses_ret_elsewhere() {
    assert_forms_refused(
        "ret_elsewhere",
        "match first.eq_dec(BitVec::ofNat(0xc3)) {",
        "match first.eq_dec(BitVec::ofNat(0xc2)) {",
    );
}

#[test]
fn refuses_call_read_as_jump() {
    assert_forms_refused(
        "call_read_as_jump",
        "Some(displacement) => Some(FormStack(CallNear(displacement)))",
        "Some(displacement) => near_form(JumpNear(displacement))",
    );
}

#[test]
fn refuses_junk_unbounded() {
    assert_determinism_refused(
        "junk_unbounded",
        "Exists<List<BitVec(8)>>(λ junk => LinuxLeaves(c, a, junk) ∧",
        "Exists<List<BitVec(8)>>(λ junk => True ∧",
    );
}

#[test]
fn refuses_answers_by_kind() {
    assert_determinism_refused(
        "answers_by_kind",
        "ReadCmd(_, _) => λ (other: ReadResult) => result = other,",
        "ReadCmd(_, _) => λ (other: ReadResult) => True,",
    );
}

#[test]
fn refuses_stat_answers_by_kind() {
    assert_determinism_refused(
        "stat_answers_by_kind",
        "StatCmd(_) => λ (other: StatResult) => result = other,",
        "StatCmd(_) => λ (other: StatResult) => True,",
    );
}
