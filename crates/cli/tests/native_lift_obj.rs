//! `heather lift-obj`: a function read out of an ELF object that a real
//! toolchain wrote, lifted to an `x86_64_asm::Prog` by an untrusted
//! disassembler and checked by the kernel through the model's *encoder*
//! (`assemble(no_fills(), prog, Nil) = bytes` by evaluation), stage D1 of
//! docs/native/verified-drop-in-equivalence-design.md.
//!
//! - A `gcc -O2 -c` leaf (`mix`, `(a ^ b) - (a & b)`) lifts with its
//!   `Site::Returns` contract, and the module checks with no axioms; a
//!   client theorem reduces the contract's register effect to the C
//!   function's meaning, so the theorem is about what GCC's bytes compute.
//! - A byte of the module's literal changed is refused by the kernel at the
//!   encoder's `refl`: the check is real.
//! - GCC's default-flags leaves with the D2 forms (`endbr64`, `lea`,
//!   `cmovcc`, `test`, `xor eax, eax`) lift and check; `add2`'s register
//!   effect reduces to `rdi + rsi`. A memory `movzx` is refused naming the
//!   byte offset and the bytes, as is a `mov` in the encoding the model does
//!   not write.
//! - Every form the model has, assembled by GNU `as`, lifts and checks: the
//!   disassembler's mirror of the encoder agrees with GNU `as` and with the
//!   library's encoder on all of them.
//! - Mode 1 (stage D3): GCC's `max_u64` and `examples/owned-native/mode1.hthr`'s
//!   `owned fn max_u64` meet the same specification, so the C object returns
//!   the `owned fn`'s answer (`c_max_refines`, no axioms); the C function
//!   with its comparison the wrong way round is refused at the specification,
//!   with a kernel-checked counterexample.
#![cfg(all(target_arch = "x86_64", target_os = "linux"))]
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn root() -> PathBuf { Path::new(env!("CARGO_MANIFEST_DIR")).join("../..") }

fn scratch(name: &str) -> PathBuf {
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let dir = root().join(format!("target/native-lift-obj-{name}-{}-{nonce}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn heather(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_heather")).current_dir(root()).args(args).output().unwrap()
}

fn text(out: &Output) -> String {
    format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))
}

fn check(files: &[&Path]) -> Output { check_in(&[], files) }

/// `heather check --deny-axioms`, with extra search paths (`-L`).
fn check_in(paths: &[&str], files: &[&Path]) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_heather"));
    cmd.current_dir(root()).args(["check", "--deny-axioms"]).args(heather_cli::showcase::native_image_args()).args(["--kernel-workers", "1"]);
    for p in paths { cmd.args(["-L", p]); }
    cmd.args(files).output().unwrap()
}

/// Leaves as GCC compiles them with its default flags (`-O2 -c`; Ubuntu's
/// GCC opens each with CET's `endbr64`). Where `gcc` is missing, GNU `as`
/// assembles the bytes GCC 13 writes for them.
const LEAF_C: &str = "#include <stdint.h>\n\
    uint64_t mix(uint64_t a, uint64_t b) { return (a ^ b) - (a & b); }\n\
    uint64_t add2(uint64_t a, uint64_t b) { return a + b; }\n\
    uint64_t max_u64(uint64_t a, uint64_t b) { return a > b ? a : b; }\n\
    uint64_t sat_sub(uint64_t a, uint64_t b) { return a > b ? a - b : 0; }\n\
    uint64_t is_zero(uint64_t a) { return a == 0; }\n\
    uint64_t sel_bit(uint64_t a, uint64_t b) { return (a & 1) ? b : a; }\n\
    uint64_t byte_of(const uint8_t *p) { return p[0]; }\n";
const LEAF_S: &str = "    .text\n    .globl mix, add2, max_u64, sat_sub, is_zero, sel_bit, byte_of\n\
    mix:\n    endbr64\n    mov %rdi, %rax\n    and %rsi, %rdi\n    xor %rsi, %rax\n    sub %rdi, %rax\n    ret\n    .size mix, .-mix\n\
    add2:\n    endbr64\n    lea (%rdi,%rsi,1), %rax\n    ret\n    .size add2, .-add2\n\
    max_u64:\n    endbr64\n    cmp %rdi, %rsi\n    mov %rdi, %rax\n    cmovae %rsi, %rax\n    ret\n    .size max_u64, .-max_u64\n\
    sat_sub:\n    endbr64\n    mov %rdi, %rax\n    xor %edx, %edx\n    sub %rsi, %rax\n    cmp %rdi, %rsi\n    cmovae %rdx, %rax\n    ret\n    .size sat_sub, .-sat_sub\n\
    is_zero:\n    endbr64\n    xor %eax, %eax\n    test %rdi, %rdi\n    sete %al\n    ret\n    .size is_zero, .-is_zero\n\
    sel_bit:\n    endbr64\n    mov %rdi, %rax\n    test $1, %dil\n    cmovne %rsi, %rax\n    ret\n    .size sel_bit, .-sel_bit\n\
    byte_of:\n    endbr64\n    movzbl (%rdi), %eax\n    ret\n    .size byte_of, .-byte_of\n";

/// `source` compiled by `gcc -O2 -c` with its default flags, else `fallback`
/// assembled by GNU `as`.
fn compiled(dir: &Path, stem: &str, source: &str, fallback: &str) -> PathBuf {
    let object = dir.join(format!("{stem}.o"));
    let c = dir.join(format!("{stem}.c"));
    std::fs::write(&c, source).unwrap();
    let gcc = Command::new("gcc").args(["-O2", "-c"]).arg(&c).arg("-o").arg(&object).output();
    if !matches!(gcc, Ok(ref out) if out.status.success()) {
        let assembly = dir.join(format!("{stem}.s"));
        std::fs::write(&assembly, fallback).unwrap();
        let out = Command::new("as").arg(&assembly).arg("-o").arg(&object).output().unwrap();
        assert!(out.status.success(), "{}", text(&out));
    }
    object
}

fn leaf_object(dir: &Path) -> PathBuf { compiled(dir, "leaf", LEAF_C, LEAF_S) }

#[test]
fn lift_obj_gcc_leaf_checks_with_its_contract() {
    let dir = scratch("leaf");
    let object = leaf_object(&dir);
    let module = dir.join("mix_lifted.hthr");
    let out = heather(&["lift-obj", object.to_str().unwrap(), "mix", "-o", module.to_str().unwrap()]);
    assert!(out.status.success(), "{}", text(&out));
    assert!(text(&out).contains("with its `Site::Returns` contract"), "{}", text(&out));
    let mut lifted = std::fs::read_to_string(&module).unwrap();
    for needle in ["theorem mix_lifted(): assemble(no_fills(), mix_prog(), Nil) = mix_bytes() { refl }", "theorem mix_returns<M>", "sha256 "] {
        assert!(lifted.contains(needle), "{needle}:\n{lifted}");
    }
    // A client of the contract: the register effect is the C function's
    // meaning, and the callee-saved registers are kept.
    lifted.push_str("\ntheorem mix_computes(g: Gprs): read_gpr(Rax, mix_popped(mix_regs(g))) = \
        read_gpr(Rdi, g).bxor(read_gpr(Rsi, g)).sub(read_gpr(Rdi, g).band(read_gpr(Rsi, g))) { refl }\n\
        theorem mix_keeps(g: Gprs): (read_gpr(Rbx, mix_popped(mix_regs(g))) = read_gpr(Rbx, g)) ∧ \
        ((read_gpr(Rbp, mix_popped(mix_regs(g))) = read_gpr(Rbp, g)) ∧ (read_gpr(R12, mix_popped(mix_regs(g))) = read_gpr(R12, g))) { ⟨refl, ⟨refl, refl⟩⟩ }\n");
    std::fs::write(&module, &lifted).unwrap();
    let out = check(&[&module]);
    assert!(out.status.success(), "{}", text(&out));

    // The negative control: one byte of the literal changed (`sub` read as
    // `add`), and the encoder's `refl` no longer holds.
    let tampered = dir.join("mix_tampered.hthr");
    let changed = lifted.replacen("BitVec::ofNat(0x29)", "BitVec::ofNat(0x01)", 1);
    assert_ne!(changed, lifted);
    std::fs::write(&tampered, changed).unwrap();
    let out = check(&[&tampered]);
    assert!(!out.status.success() && text(&out).contains("mix_lifted"), "{}", text(&out));
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn lift_obj_gcc_leaf_forms_check() {
    let dir = scratch("forms");
    let object = leaf_object(&dir);
    let mut modules = Vec::new();
    for symbol in ["add2", "max_u64", "sat_sub", "is_zero", "sel_bit"] {
        let module = dir.join(format!("{symbol}_lifted.hthr"));
        let out = heather(&["lift-obj", object.to_str().unwrap(), symbol, "-o", module.to_str().unwrap()]);
        assert!(out.status.success() && text(&out).contains("with its `Site::Returns` contract"), "{}", text(&out));
        modules.push(module);
    }
    let mut add2 = std::fs::read_to_string(&modules[0]).unwrap();
    assert!(add2.contains("Lea(Rax, SibPlain(BRdi, Rsi, Times1))"), "{add2}");
    // LEA's register effect is the C function's sum.
    add2.push_str("\ntheorem add2_computes(g: Gprs): read_gpr(Rax, add2_popped(add2_regs(g))) = read_gpr(Rdi, g).add(read_gpr(Rsi, g)) { refl }\n");
    std::fs::write(&modules[0], &add2).unwrap();
    for (module, form) in modules.iter().zip(["Lea(", "Cmov(AE, Rax, Rsi)", "Alu32Low(Xor32, Edx, Edx)", "Alu32Low(Xor32, Eax, Eax)", "TestRI8(Dil, "]) {
        let lifted = std::fs::read_to_string(module).unwrap();
        assert!(lifted.contains(form), "{form}:\n{lifted}");
    }
    let out = check(&modules.iter().map(|m| m.as_path()).collect::<Vec<_>>());
    assert!(out.status.success(), "{}", text(&out));
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn lift_obj_refuses_what_the_model_does_not_step() {
    let dir = scratch("refused");
    let object = leaf_object(&dir);
    // A byte load zero-extended into EAX: the model's MOVZX forms are
    // register to register.
    let out = heather(&["lift-obj", object.to_str().unwrap(), "byte_of"]);
    let said = text(&out);
    assert_eq!(out.status.code(), Some(1), "{said}");
    // At 0x4 after GCC's `endbr64`, at 0x0 from a GCC built without CET.
    assert!(said.contains("cannot lift `byte_of`") && (said.contains("byte offset 0x4") || said.contains("byte offset 0x0"))
        && said.contains("bytes 0f b6 07") && said.contains("MOVZX"), "{said}");

    // `mov rax, rdi` as `8b /r`: an operation the model has, in the encoding
    // it does not write.
    let assembly = dir.join("other.s");
    std::fs::write(&assembly, "    .text\n    .globl other, data_word\nother:\n    {load} mov %rdi, %rax\n    ret\n    .size other, .-other\n\
        \n    .data\ndata_word:\n    .quad 7\n    .size data_word, 8\n").unwrap();
    let other = dir.join("other.o");
    let built = Command::new("as").arg(&assembly).arg("-o").arg(&other).output().unwrap();
    assert!(built.status.success(), "{}", text(&built));
    let out = heather(&["lift-obj", other.to_str().unwrap(), "other"]);
    let said = text(&out);
    assert_eq!(out.status.code(), Some(1), "{said}");
    assert!(said.contains("byte offset 0x0") && said.contains("48 8b c7") && said.contains("MovRR(Rax, Rdi)") && said.contains("48 89 f8"), "{said}");
    let out = heather(&["lift-obj", other.to_str().unwrap(), "data_word"]);
    assert!(out.status.code() == Some(1) && text(&out).contains("not executable"), "{}", text(&out));
    let out = heather(&["lift-obj", other.to_str().unwrap(), "missing"]);
    assert!(out.status.code() == Some(1) && text(&out).contains("no symbol `missing`"), "{}", text(&out));
    std::fs::remove_dir_all(dir).unwrap();
}

/// Every form the model has, in GNU `as`'s encodings (`{rex}` where the
/// model writes a REX that `as` would leave out, `{disp32}` for the near
/// jumps), in one function.
const EVERY_FORM: &str = "    .text\n    .globl every\nevery:\n\
    endbr64\n    lea (%rdi,%rsi,1), %rax\n    lea 7(%rdi,%rdi,2), %rax\n    lea 1000(%rdi,%rsi,8), %r9\n    lea (%r12,%r13,4), %r11\n\
    lea (%rsp), %rax\n    lea 1(%rdi), %rax\n    lea -8(%rbp), %rdx\n    lea 4096(%r13), %rcx\n\
    cmp %rsi, %rdi\n    cmovb %rdx, %rax\n    cmovne %r9, %r12\n    cmovg %rax, %r15\n\
    xor %eax, %eax\n    mov %edi, %eax\n    add %ecx, %edx\n    sub %ebx, %esi\n    and %edi, %ecx\n    or %eax, %ebp\n\
    cmp %esi, %edi\n    test %eax, %ebx\n    mov $5, %eax\n    mov $0xdeadbeef, %edi\n\
    test $0x100, %rax\n    test $0x100, %rdi\n    test $0x100, %r12\n    test $0x100, %eax\n    test $0x100, %edi\n    test $0x100, %r9d\n\
    test $1, %al\n    test $1, %cl\n    test $1, %dil\n    test $1, %r10b\n\
    movzbl %dil, %eax\n    movzbq %sil, %rax\n    movzwl %r9w, %eax\n    movsbq %al, %rdx\n    movswq %r14w, %r8\n\
    movzbl %cl, %eax\n    movswl %cx, %edx\n    movsbl %bl, %esi\n    movslq %edi, %rax\n    movslq %r11d, %r10\n\
    mov %rdi, %rax\n    add %rsi, %r9\n    sub %r12, %rbx\n    and %r15, %r8\n    or %rcx, %rdx\n    xor %rsi, %rsi\n\
    cmp %rsi, %rdi\n    setb %al\n    setl %sil\n    sete %r10b\n    test %rax, %r11\n    movabs $0x1122334455667788, %r13\n\
    add $1, %rbx\n    add $1000, %rbx\n    shr %rax\n    shl $3, %r14\n    sar $5, %rdx\n    {rex} bswap %eax\n    bswap %r9d\n\
    cmp $3, %rbx\n    cmp $1000, %rbx\n    {rex} mov $7, %eax\n    mov $9, %r8d\n    {rex} mov %eax, %eax\n    mov %r10d, %r10d\n\
    {rex} ror $7, %ecx\n    imul %rdi, %rax\n    mul %rsi\n    div %rsi\n    shl %cl, %rax\n    sar %cl, %r12\n\
1:\n    mov (%rdi), %rax\n    mov (%rsp), %rbx\n    mov (%r13), %rcx\n    movzbq (%rsi), %rdx\n    movzbq (%rbp), %r9\n\
    mov %rax, (%rdi)\n    {rex} mov %al, (%rdi)\n    mov %r9b, (%r14)\n    mov %rax, 8(%rsp)\n    mov -8(%rsp), %rcx\n\
    mov %rdx, 4096(%rsp)\n    mov 4096(%rsp), %r15\n    jne 1b\n    jmp 2f\n    je 1b\n    {disp32} jne 2f\n    {disp32} jmp 1b\n\
2:\n    call 3f\n    syscall\n3:\n    ret\n    .size every, .-every\n";

#[test]
fn lift_obj_reads_every_modelled_form() {
    let dir = scratch("every");
    let assembly = dir.join("every.s");
    std::fs::write(&assembly, EVERY_FORM).unwrap();
    let object = dir.join("every.o");
    let built = Command::new("as").arg(&assembly).arg("-o").arg(&object).output().unwrap();
    assert!(built.status.success(), "{}", text(&built));
    let module = dir.join("every_lifted.hthr");
    let out = heather(&["lift-obj", object.to_str().unwrap(), "every", "-o", module.to_str().unwrap()]);
    assert!(out.status.success(), "{}", text(&out));
    let lifted = std::fs::read_to_string(&module).unwrap();
    assert!(lifted.contains("Guarded(every_block0())") && lifted.contains("CallTo(3)") && !lifted.contains("every_returns"), "{lifted}");
    let out = check(&[&module]);
    assert!(out.status.success(), "{}", text(&out));
    std::fs::remove_dir_all(dir).unwrap();
}

/// GCC's `max_u64`, and the same function with its comparison the wrong way
/// round (the negative control). The fallbacks are GCC 13's bytes.
const MAX_C: &str = "#include <stdint.h>\nuint64_t max_u64(uint64_t a, uint64_t b) { return a > b ? a : b; }\n";
const MAX_S: &str = "    .text\n    .globl max_u64\nmax_u64:\n    endbr64\n    cmp %rdi, %rsi\n    mov %rdi, %rax\n    cmovae %rsi, %rax\n    ret\n    .size max_u64, .-max_u64\n";
const BUGGY_C: &str = "#include <stdint.h>\nuint64_t max_u64(uint64_t a, uint64_t b) { return a < b ? a : b; }\n";
const BUGGY_S: &str = "    .text\n    .globl max_u64\nmax_u64:\n    endbr64\n    cmp %rdi, %rsi\n    mov %rdi, %rax\n    cmovbe %rsi, %rax\n    ret\n    .size max_u64, .-max_u64\n";

/// Mode 1, appended to the lifted module: the C object meets `max_spec`
/// through its CMP's borrow, so by `trans` it returns the `owned fn`'s
/// answer; and the drop-in statement, its `Site::Returns` contract restated
/// at that answer with the callee-saved registers kept.
const MODE1: &str = r#"
// ---------------------------------------------------------------------------
// Mode 1 (docs/native/verified-drop-in-equivalence-design.md §4): the C
// object and examples/owned-native/mode1.hthr's `owned fn` meet the same
// specification.

theorem c_max_meets_spec(g: Gprs): read_gpr(Rax, c_max_popped(c_max_regs(g))) = max_spec(read_gpr(Rdi, g), read_gpr(Rsi, g)) {
    let effect: (read_gpr(Rax, c_max_popped(c_max_regs(g))) =
        select(!read_gpr(Rsi, g).borrow_sub_bit(read_gpr(Rdi, g)), read_gpr(Rsi, g), read_gpr(Rdi, g))) = refl;
    trans(effect, sym(max_spec_by_borrow(read_gpr(Rdi, g), read_gpr(Rsi, g))))
}

theorem c_max_is_owned(g: Gprs): read_gpr(Rax, c_max_popped(c_max_regs(g))) = max_u64(read_gpr(Rdi, g), read_gpr(Rsi, g)) {
    trans(c_max_meets_spec(g), sym(max_u64_meets_spec(read_gpr(Rdi, g), read_gpr(Rsi, g))))
}

fn c_max_kept(s, t: Gprs) → Type {
    (read_gpr(Rbx, t) = read_gpr(Rbx, s)) ∧ ((read_gpr(Rbp, t) = read_gpr(Rbp, s)) ∧ ((read_gpr(R12, t) = read_gpr(R12, s)) ∧
        ((read_gpr(R13, t) = read_gpr(R13, s)) ∧ ((read_gpr(R14, t) = read_gpr(R14, s)) ∧ (read_gpr(R15, t) = read_gpr(R15, s))))))
}

theorem c_max_refines<M>(fetch: FetchAccess<M>, data: ByteReadAccess<M>, origin: BitVec(64), stack: Stack<M>(fetch, data)):
    Site<M>(fetch, data, c_max_prog(), Nil, origin).Returns(stack, 0, λ _ _ => True,
        λ _ s t => (read_gpr(Rax, t.gprs) = max_u64(read_gpr(Rdi, s.gprs), read_gpr(Rsi, s.gprs))) ∧
            (c_max_kept(s.gprs, t.gprs) ∧ (t.memory = s.memory))) {
    Site<M>(fetch, data, c_max_prog(), Nil, origin).returns_implies(stack, 0, λ _ _ => True,
        λ _ s t => (t.gprs = c_max_popped(c_max_regs(s.gprs))) ∧ (t.memory = s.memory),
        λ _ s t => (read_gpr(Rax, t.gprs) = max_u64(read_gpr(Rdi, s.gprs), read_gpr(Rsi, s.gprs))) ∧
            (c_max_kept(s.gprs, t.gprs) ∧ (t.memory = s.memory)),
        c_max_returns<M>(fetch, data, origin, stack),
        λ i s t room held => {
            let regs = held.left;
            let at = λ (r: Gpr) => cong_fn<Gprs, BitVec(64)>(λ x => read_gpr(r, x), regs);
            ⟨trans(at(Rax), c_max_is_owned(s.gprs)),
                ⟨⟨at(Rbx), ⟨at(Rbp), ⟨at(R12), ⟨at(R13), ⟨at(R14), at(R15)⟩⟩⟩⟩⟩, held.right⟩⟩
        })
}
"#;

/// The negative control's witness: at `a = 2, b = 1` the object answers 1
/// where the specification answers 2, checked by the kernel.
const REFUTED: &str = r#"
theorem c_max_refuted(): ¬((g: Gprs) → read_gpr(Rax, c_max_popped(c_max_regs(g))) = max_spec(read_gpr(Rdi, g), read_gpr(Rsi, g))) {
    λ all => absurd(cong_fn<BitVec(64), Nat>(λ x => x.toNat(),
        all(write_gpr(Rdi, BitVec::ofNat(2), write_gpr(Rsi, BitVec::ofNat(1), zero_gprs())))))
}
"#;

/// The lifted module of `object`'s `max_u64` as `c_max`, importing `mode1`,
/// with `extra` appended.
fn mode1_module(dir: &Path, object: &Path, out: &str, extra: &[&str]) -> PathBuf {
    let module = dir.join(out);
    let lifted = heather(&["lift-obj", object.to_str().unwrap(), "max_u64", "--name", "c_max", "-o", module.to_str().unwrap()]);
    assert!(lifted.status.success() && text(&lifted).contains("with its `Site::Returns` contract"), "{}", text(&lifted));
    let mut body = std::fs::read_to_string(&module).unwrap().replacen("import x86_64_stack_runs;\n", "import x86_64_stack_runs;\nimport mode1;\n", 1);
    for e in extra { body.push_str(e); }
    std::fs::write(&module, body).unwrap();
    module
}

const MODE1_PATHS: [&str; 3] = ["lib/std", "lib", "examples/owned-native"];

#[test]
fn lift_obj_mode1_meets_the_owned_fn() {
    let dir = scratch("mode1");
    let object = compiled(&dir, "max", MAX_C, MAX_S);
    let module = mode1_module(&dir, &object, "c_max.hthr", &[MODE1]);
    let out = check_in(&MODE1_PATHS, &[&module]);
    assert!(out.status.success(), "{}", text(&out));

    // The negative control: `a < b ? a : b` lifts (a CMOVBE where GCC's
    // `max_u64` has CMOVAE) but does not meet the specification, so nothing
    // after it is proved, and the witness that it differs is.
    let buggy = compiled(&dir, "buggy", BUGGY_C, BUGGY_S);
    let module = mode1_module(&dir, &buggy, "c_max_buggy.hthr", &[MODE1, REFUTED]);
    assert!(std::fs::read_to_string(&module).unwrap().contains("Cmov(BE, Rax, Rsi)"));
    let out = check_in(&MODE1_PATHS, &[&module]);
    let said = text(&out);
    assert!(!out.status.success() && said.contains("the kernel rejected `c_max_meets_spec`"), "{said}");
    assert!(!said.contains("rejected `c_max_refuted`") && !said.contains("c_max_refuted`:"), "{said}");
    std::fs::remove_dir_all(dir).unwrap();
}
