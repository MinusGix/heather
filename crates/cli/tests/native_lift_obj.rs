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
//! - GCC's `add2` (`lea rax, [rdi + rsi]`) is refused, naming the byte offset
//!   and the bytes, as is a `mov` in the encoding the model does not write.
//! - Every form the model has, assembled by GNU `as`, lifts and checks: the
//!   disassembler's mirror of the encoder agrees with GNU `as` and with the
//!   library's encoder on all of them.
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

fn check(files: &[&Path]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_heather")).current_dir(root()).args(["check", "--deny-axioms"])
        .args(heather_cli::showcase::native_image_args()).args(["--kernel-workers", "1"]).args(files).output().unwrap()
}

/// `mix` and `add2` as GCC compiles them, without CET's `endbr64` (no
/// modelled step). Where `gcc` is missing, GNU `as` assembles the bytes GCC
/// 13 writes for them.
const LEAF_C: &str = "#include <stdint.h>\n\
    uint64_t mix(uint64_t a, uint64_t b) { return (a ^ b) - (a & b); }\n\
    uint64_t add2(uint64_t a, uint64_t b) { return a + b; }\n";
const LEAF_S: &str = "    .text\n    .globl mix, add2\nmix:\n    mov %rdi, %rax\n    and %rsi, %rdi\n    xor %rsi, %rax\n    sub %rdi, %rax\n    ret\n    .size mix, .-mix\n\
    add2:\n    lea (%rdi,%rsi,1), %rax\n    ret\n    .size add2, .-add2\n";

fn leaf_object(dir: &Path) -> PathBuf {
    let object = dir.join("leaf.o");
    let source = dir.join("leaf.c");
    std::fs::write(&source, LEAF_C).unwrap();
    let gcc = Command::new("gcc").args(["-O2", "-fcf-protection=none", "-c"]).arg(&source).arg("-o").arg(&object).output();
    if !matches!(gcc, Ok(ref out) if out.status.success()) {
        let assembly = dir.join("leaf.s");
        std::fs::write(&assembly, LEAF_S).unwrap();
        let out = Command::new("as").arg(&assembly).arg("-o").arg(&object).output().unwrap();
        assert!(out.status.success(), "{}", text(&out));
    }
    object
}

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
fn lift_obj_refuses_what_the_model_does_not_step() {
    let dir = scratch("refused");
    let object = leaf_object(&dir);
    let out = heather(&["lift-obj", object.to_str().unwrap(), "add2"]);
    let said = text(&out);
    assert_eq!(out.status.code(), Some(1), "{said}");
    assert!(said.contains("cannot lift `add2`") && said.contains("byte offset 0x0") && said.contains("48 8d 04 37") && said.contains("LEA"), "{said}");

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
