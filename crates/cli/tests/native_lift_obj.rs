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
//!   effect reduces to `rdi + rsi`. A word `movzx` from memory is refused
//!   naming the byte offset and the bytes, as is a `mov` in the encoding the
//!   model does not write.
//! - GCC's byte scans (stage D2b: `movzx`/`movsx` and `cmp` of a byte in
//!   memory, `.p2align`'s NOPs, `byte_of`, checksum and search loops) lift
//!   and check.
//! - Every form the model has, assembled by GNU `as`, lifts and checks: the
//!   disassembler's mirror of the encoder agrees with GNU `as` and with the
//!   library's encoder on all of them.
//! - Mode 1 (stage D3): GCC's `max_u64` and `examples/owned-native/mode1.hthr`'s
//!   `owned fn max_u64` meet the same specification, so the C object returns
//!   the `owned fn`'s answer (`c_max_refines`, no axioms), its register
//!   effect meeting the specification by `bv_decide`; the C function with
//!   its comparison the wrong way round is refused at the specification,
//!   the refusal names a counterexample found by evaluation, and a theorem
//!   built from that counterexample refutes the claim.
//! - Mode 1 for a loop (stage D3-loops): GCC's `sum_bytes` loop is proved to
//!   return `examples/owned-native/mode1_loop.hthr`'s `owned fn`'s answer
//!   (crates/cli/tests/fixtures/lift_obj/c_sum_mode1.hthr, no axioms); the
//!   same proof over the loop reading `p[i + 1]` is refused.
//! - A second loop (`first_index`, memchr's shape, rotated by GCC) is proved
//!   to return the D0 `owned fn memchr8`'s answer over x86_64_loop_runs's
//!   leaf layer (crates/cli/tests/fixtures/lift_obj/c_find_mode1.hthr, no
//!   axioms); the inverted compare is refused at the item that differs.
//! - A third loop (`strlen`, rotated by GCC, a pointer walk) is proved to
//!   return `memchr8`'s answer at the byte zero with `x86_64_walk`'s
//!   tactics, which find each item by its offset (no program positions in
//!   the proof); the newline-terminated loop is refused at its compare.
//! - `heather audit-obj` (stage D5) over a multi-function GCC object: proved
//!   only where a declared proof checks, lifted reported as bytes only, the
//!   gray functions' blockers censused, the model's boundary stated.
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

fn leaf_object(dir: &Path) -> PathBuf { gcc13_or_as(dir, "leaf", LEAF_C, LEAF_S) }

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
    // `mov rax, rdi` as `8b /r`: an operation the model has, in the encoding
    // it does not write; and a word zero-extended from memory, which the
    // model's byte forms do not read.
    let assembly = dir.join("other.s");
    std::fs::write(&assembly, "    .text\n    .globl other, word_of, data_word\nother:\n    {load} mov %rdi, %rax\n    ret\n    .size other, .-other\n\
        word_of:\n    endbr64\n    movzwl (%rdi), %eax\n    ret\n    .size word_of, .-word_of\n\
        \n    .data\ndata_word:\n    .quad 7\n    .size data_word, 8\n").unwrap();
    let other = dir.join("other.o");
    let built = Command::new("as").arg(&assembly).arg("-o").arg(&other).output().unwrap();
    assert!(built.status.success(), "{}", text(&built));
    let out = heather(&["lift-obj", other.to_str().unwrap(), "word_of"]);
    let said = text(&out);
    assert_eq!(out.status.code(), Some(1), "{said}");
    assert!(said.contains("cannot lift `word_of`") && said.contains("byte offset 0x4") && said.contains("bytes 0f b7 07") && said.contains("MOVZX"), "{said}");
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
    movzbl (%rdi), %edx\n    movzbl 3(%rdi,%rsi), %eax\n    movsbl -1(%rdi), %r8d\n    movzbl 4096(%r12,%r13,8), %r15d\n\
    cmpb $0, (%rdi)\n    cmpb %dl, (%rax)\n    cmpb %sil, (%rdi,%rcx)\n    cmpb $7, 256(%r9,%r12,8)\n\
    add $1, %eax\n    or $-1, %ecx\n    and $0x7f, %r9d\n    sub $3, %esi\n    xor $5, %edi\n    cmp $9, %r11d\n\
    add $0x12345678, %eax\n    and $0xffff, %ecx\n    cmp $1000, %r8d\n    rol $3, %eax\n    shl $4, %r10d\n    shr %edx\n\
    sar %cl, %esi\n    not %eax\n    neg %r12d\n    cmp %cl, %al\n    test %dl, %dl\n    cmp %ah, %bl\n    test %sil, %dil\n\
    cmp %r9b, %r8b\n    cmp $0x2f, %al\n    cmp $9, %dl\n    cmp $9, %sil\n    cmp $9, %r10b\n\
    imul $16777619, %eax, %eax\n    imul $1000, %r9d, %edx\n\
    sub %r8d, %eax\n    mov %eax, %r9d\n    add %r10d, %r11d\n    {load} mov %r12d, %r12d\n    xor %r15d, %r15d\n\
    .nops 1\n    .nops 2\n    .nops 3\n    .nops 4\n    .nops 5\n    .nops 6\n    .nops 7\n    .nops 8\n    .nops 9\n    .nops 10\n    .nops 11\n\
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

/// Byte scans as GCC compiles them (`-O2 -c`, stage D2b): a checksum, a
/// search, a count, a skip and a signed sum. The fallback is GCC 13's
/// assembly for them.
const SCANS_C: &str = "#include <stdint.h>\n#include <stddef.h>\n\
    uint64_t sum_bytes(const uint8_t *p, size_t n) { uint64_t s = 0; for (size_t i = 0; i < n; i++) s += p[i]; return s; }\n\
    const uint8_t *find_byte(const uint8_t *p, size_t n, uint8_t c) { for (size_t i = 0; i < n; i++) if (p[i] == c) return p + i; return 0; }\n\
    size_t count_byte(const uint8_t *p, size_t n, uint8_t c) { size_t k = 0; for (size_t i = 0; i < n; i++) k += p[i] == c; return k; }\n\
    uint64_t skip_spaces(const uint8_t *p, size_t n) { size_t i = 0; while (i < n && p[i] == ' ') i++; return i; }\n\
    int32_t sum_signed(const int8_t *p, size_t n) { int32_t s = 0; for (size_t i = 0; i < n; i++) s += p[i]; return s; }\n";
const SCANS_S: &str = "    .text\n    .p2align 4\n    .globl sum_bytes\nsum_bytes:\n    endbr64\n    testq %rsi, %rsi\n\
    je .L4\n    addq %rdi, %rsi\n    xorl %eax, %eax\n    .p2align 4,,10\n    .p2align 3\n.L3:\n\
    movzbl (%rdi), %edx\n    addq $1, %rdi\n    addq %rdx, %rax\n    cmpq %rsi, %rdi\n    jne .L3\n    ret\n\
    .p2align 4,,10\n    .p2align 3\n.L4:\n    xorl %eax, %eax\n    ret\n    .size sum_bytes, .-sum_bytes\n\
    .p2align 4\n    .globl find_byte\nfind_byte:\n    endbr64\n    movq %rdi, %rax\n    testq %rsi, %rsi\n\
    je .L10\n    addq %rdi, %rsi\n    jmp .L9\n    .p2align 4,,10\n    .p2align 3\n.L12:\n\
    addq $1, %rax\n    cmpq %rsi, %rax\n    je .L10\n.L9:\n    cmpb %dl, (%rax)\n    jne .L12\n\
    ret\n    .p2align 4,,10\n    .p2align 3\n.L10:\n    xorl %eax, %eax\n    ret\n\
    .size find_byte, .-find_byte\n    .p2align 4\n    .globl count_byte\ncount_byte:\n    endbr64\n    testq %rsi, %rsi\n\
    je .L16\n    addq %rdi, %rsi\n    xorl %eax, %eax\n    .p2align 4,,10\n    .p2align 3\n.L15:\n\
    xorl %ecx, %ecx\n    cmpb %dl, (%rdi)\n    sete %cl\n    addq $1, %rdi\n    addq %rcx, %rax\n    cmpq %rdi, %rsi\n\
    jne .L15\n    ret\n    .p2align 4,,10\n    .p2align 3\n.L16:\n    xorl %eax, %eax\n\
    ret\n    .size count_byte, .-count_byte\n    .p2align 4\n    .globl skip_spaces\nskip_spaces:\n    endbr64\n\
    movq %rsi, %rax\n    xorl %edx, %edx\n    testq %rsi, %rsi\n    jne .L19\n    ret\n    .p2align 4,,10\n\
    .p2align 3\n.L21:\n    addq $1, %rdx\n    cmpq %rdx, %rax\n    je .L20\n.L19:\n\
    cmpb $32, (%rdi,%rdx)\n    je .L21\n    movq %rdx, %rax\n.L20:\n    ret\n    .size skip_spaces, .-skip_spaces\n\
    .p2align 4\n    .globl sum_signed\nsum_signed:\n    endbr64\n    testq %rsi, %rsi\n    je .L27\n\
    addq %rdi, %rsi\n    xorl %eax, %eax\n    .p2align 4,,10\n    .p2align 3\n.L26:\n    movsbl (%rdi), %edx\n\
    addq $1, %rdi\n    addl %edx, %eax\n    cmpq %rsi, %rdi\n    jne .L26\n    ret\n    .p2align 4,,10\n\
    .p2align 3\n.L27:\n    xorl %eax, %eax\n    ret\n    .size sum_signed, .-sum_signed\n";

#[test]
fn lift_obj_gcc_byte_scans_check() {
    let dir = scratch("scans");
    let leaf = leaf_object(&dir);
    let scans = gcc13_or_as(&dir, "scans", SCANS_C, SCANS_S);
    let mut modules = Vec::new();
    for (object, symbol, form) in [
        (&leaf, "byte_of", "asm_memory(ByteRead(False, Rax, AtBase(PRdi)))"),
        (&scans, "sum_bytes", "asm_memory(ByteRead(False, Rdx, AtBase(PRdi)))"),
        (&scans, "find_byte", "asm_memory(CompareByteReg(AtBase(PRax), Dl))"),
        (&scans, "count_byte", "asm_memory(CompareByteReg(AtBase(PRdi), Dl))"),
        (&scans, "skip_spaces", "asm_memory(CompareByteImm(AtLea(SibPlain(BRdi, Rdx, Times1)), BitVec::ofNat(0x20)))"),
        (&scans, "sum_signed", "asm_memory(ByteRead(True, Rdx, AtBase(PRdi)))"),
    ] {
        let module = dir.join(format!("{symbol}_lifted.hthr"));
        let out = heather(&["lift-obj", object.to_str().unwrap(), symbol, "-o", module.to_str().unwrap()]);
        assert!(out.status.success(), "{}", text(&out));
        let lifted = std::fs::read_to_string(&module).unwrap();
        assert!(lifted.contains(form) && lifted.contains("import x86_64_memory_operand;"), "{form}:\n{lifted}");
        modules.push(module);
    }
    // The loop's padding is GNU `as`'s NOP, and the loop's JNE goes back.
    let sum = std::fs::read_to_string(&modules[1]).unwrap();
    assert!(sum.contains("Nop(Nop2)") && sum.contains("JccShort(NE, 1)"), "{sum}");
    let out = check(&modules.iter().map(|m| m.as_path()).collect::<Vec<_>>());
    assert!(out.status.success(), "{}", text(&out));
    std::fs::remove_dir_all(dir).unwrap();
}

/// GCC's `max_u64`, and the same function with its comparison the wrong way
/// round (the negative control). The fallbacks are GCC 13's bytes.
const MAX_C: &str = "#include <stdint.h>\nuint64_t max_u64(uint64_t a, uint64_t b) { return a > b ? a : b; }\n";
const MAX_S: &str = "    .text\n    .globl max_u64\nmax_u64:\n    endbr64\n    cmp %rdi, %rsi\n    mov %rdi, %rax\n    cmovae %rsi, %rax\n    ret\n    .size max_u64, .-max_u64\n";
const BUGGY_C: &str = "#include <stdint.h>\nuint64_t max_u64(uint64_t a, uint64_t b) { return a < b ? a : b; }\n";
const BUGGY_S: &str = "    .text\n    .globl max_u64\nmax_u64:\n    endbr64\n    cmp %rdi, %rsi\n    mov %rdi, %rax\n    cmovbe %rsi, %rax\n    ret\n    .size max_u64, .-max_u64\n";

/// Mode 1, appended to the lifted module: the C object's register effect
/// meets `max_spec` by `bv_decide` (which reads RAX through the CMOV's
/// select on the CMP's flags), so by `trans` it returns the `owned fn`'s
/// answer; and the drop-in statement, its `Site::Returns` contract restated
/// at that answer with the callee-saved registers kept.
const MODE1: &str = r#"
// ---------------------------------------------------------------------------
// Mode 1 (docs/native/verified-drop-in-equivalence-design.md §4): the C
// object and examples/owned-native/mode1.hthr's `owned fn` meet the same
// specification.

theorem c_max_meets_spec(g: Gprs): read_gpr(Rax, c_max_popped(c_max_regs(g))) = max_spec(read_gpr(Rdi, g), read_gpr(Rsi, g)) { by bv_decide() }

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

/// The negative control's claim at its arguments: the object called with
/// `a` in RDI and `b` in RSI meets `max_spec`. `bv_decide` refutes it
/// itself (split on the CMP's carry, the CMOVBE's ZF read with its helper
/// calls shared), naming its model, and the refusal also names a
/// counterexample `counterexample.rs` found by evaluating small values,
/// confirmed in the kernel's evaluator.
const AT_ARGS: &str = "
fn c_max_at(a, b: u64) → u64 { read_gpr(Rax, c_max_popped(c_max_regs(write_gpr(Rdi, a, write_gpr(Rsi, b, zero_gprs()))))) }
";
const CLAIM_AT_ARGS: &str = "
theorem c_max_meets_spec_at(a, b: u64): c_max_at(a, b) = max_spec(a, b) { by bv_decide() }
";

/// A counterexample as a refusal names it: `counterexample: a = …, b = …`,
/// and the next line, `the goal is false there: LHS `…` = l, RHS `…` = r`,
/// the object's answer and the specification's there.
struct Witness { a: u64, b: u64, object: u64, spec: u64 }

/// `bv_decide`'s own model, as it names one: `the claim is false at b = …,
/// a = …`.
fn blasted_counterexample(said: &str) -> Option<(u64, u64)> {
    let named = said.lines().find_map(|l| l.split_once("bv_decide: the claim is false at ").map(|(_, r)| r))?;
    let value = |name: &str| named.split(", ").find_map(|kv| kv.strip_prefix(name)?.strip_prefix(" = ")?.parse().ok());
    Some((value("a")?, value("b")?))
}

fn counterexample(said: &str) -> Option<Witness> {
    let lines: Vec<&str> = said.lines().map(str::trim).collect();
    lines.windows(2).find_map(|w| {
        let named = w[0].strip_prefix("counterexample: ")?;
        let value = |name: &str| named.split(", ").find_map(|kv| kv.strip_prefix(name)?.strip_prefix(" = ")?.parse().ok());
        let sides = w[1].strip_prefix("the goal is false there: LHS ")?;
        let (lhs, rhs) = sides.split_once(", RHS ")?;
        let answer = |side: &str| side.rsplit_once(" = ")?.1.parse().ok();
        Some(Witness { a: value("a")?, b: value("b")?, object: answer(lhs)?, spec: answer(rhs)? })
    })
}

/// The refutation of the drop-in claim `c_max_meets_spec` states, at the
/// register file holding a counterexample's `a` and `b`: the kernel computes
/// the object's answer and the specification's there (`refl`), and
/// `bv_decide` proves the two differ.
fn refuted(w: &Witness) -> String {
    let (a, b, object, spec) = (w.a, w.b, w.object, w.spec);
    format!(r#"
fn c_max_witness() → Gprs {{ write_gpr(Rdi, BitVec::ofNat({a}), write_gpr(Rsi, BitVec::ofNat({b}), zero_gprs())) }}
theorem c_max_answers(): read_gpr(Rax, c_max_popped(c_max_regs(c_max_witness()))) = BitVec::ofNat({object}) {{ refl }}
theorem c_max_spec_answers(): max_spec(read_gpr(Rdi, c_max_witness()), read_gpr(Rsi, c_max_witness())) = BitVec::ofNat({spec}) {{ refl }}
theorem c_max_answers_differ(x, y: u64, hx: x = {object}, hy: y = {spec}): x ≠ y {{ by bv_decide() }}
theorem c_max_refuted(): ¬((g: Gprs) → read_gpr(Rax, c_max_popped(c_max_regs(g))) = max_spec(read_gpr(Rdi, g), read_gpr(Rsi, g))) {{
    λ all => c_max_answers_differ(read_gpr(Rax, c_max_popped(c_max_regs(c_max_witness()))),
        max_spec(read_gpr(Rdi, c_max_witness()), read_gpr(Rsi, c_max_witness())),
        c_max_answers(), c_max_spec_answers(), all(c_max_witness()))
}}
"#)
}

/// The lifted module of `object`'s `max_u64` as `c_max`, importing `mode1`
/// and `bv_decide`,
/// with `extra` appended.
fn mode1_module(dir: &Path, object: &Path, out: &str, extra: &[&str]) -> PathBuf {
    let module = dir.join(out);
    let lifted = heather(&["lift-obj", object.to_str().unwrap(), "max_u64", "--name", "c_max", "-o", module.to_str().unwrap()]);
    assert!(lifted.status.success() && text(&lifted).contains("with its `Site::Returns` contract"), "{}", text(&lifted));
    let mut body = std::fs::read_to_string(&module).unwrap().replacen("import x86_64_stack_runs;\n", "import x86_64_stack_runs;\nimport mode1;\nimport bv_decide;\n", 1);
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
    // after it is proved; the refusal at its arguments names two
    // counterexamples, found, not written here (`bv_decide`'s model and
    // `counterexample.rs`'s small values), and the theorem built from each
    // that the claim is false checks.
    let buggy = compiled(&dir, "buggy", BUGGY_C, BUGGY_S);
    let module = mode1_module(&dir, &buggy, "c_max_buggy.hthr", &[MODE1, AT_ARGS, CLAIM_AT_ARGS]);
    assert!(std::fs::read_to_string(&module).unwrap().contains("Cmov(BE, Rax, Rsi)"));
    let out = check_in(&MODE1_PATHS, &[&module]);
    let said = text(&out);
    assert!(!out.status.success() && said.contains("`by bv_decide(…)`: the tactic failed"), "{said}");
    // The claim over a whole register file is not refuted outright: its
    // registers are words read whole, whose values the model may not tie.
    // Deciding that (a split on the CMP's carry, each case read past the
    // blasting budget) stays inside the tactic's request budget.
    assert!(said.contains("if those values are possible together") && !said.contains("requests without finishing"), "{said}");
    assert!(!said.contains("cannot read"), "{said}");
    let w = counterexample(&said).unwrap_or_else(|| panic!("no counterexample named: {said}"));
    assert!(w.a != w.b && w.object != w.spec, "{said}");
    // `bv_decide`'s model, with the answers the object (the minimum) and
    // the specification (the maximum) give there: the kernel computes both.
    let (a, b) = blasted_counterexample(&said).unwrap_or_else(|| panic!("bv_decide named no counterexample: {said}"));
    assert!(a != b, "{said}");
    let blasted = Witness { a, b, object: a.min(b), spec: a.max(b) };
    for (out_name, w) in [("c_max_refuted.hthr", &w), ("c_max_refuted_blasted.hthr", &blasted)] {
        let module = mode1_module(&dir, &buggy, out_name, &[&refuted(w)]);
        let out = check_in(&MODE1_PATHS, &[&module]);
        assert!(out.status.success(), "the counterexample a = {}, b = {} does not refute the claim: {}", w.a, w.b, text(&out));
    }
    // The answers are the kernel's, not the report's: swapped, they are refused.
    let swapped = Witness { object: w.spec, spec: w.object, ..w };
    let module = mode1_module(&dir, &buggy, "c_max_not_refuted.hthr", &[&refuted(&swapped)]);
    let out = check_in(&MODE1_PATHS, &[&module]);
    assert!(!out.status.success() && text(&out).contains("c_max_answers"), "{}", text(&out));
    std::fs::remove_dir_all(dir).unwrap();
}

/// GCC's `sum_bytes`, and the same loop reading `p[i + 1]` (the negative
/// control): GCC 13's code, from GCC 13 where it is installed, else its
/// assembly by GNU `as`. The loop's proof is about these bytes, so another
/// GCC's (another layout) is not used.
const SUM_C: &str = "#include <stdint.h>\n#include <stddef.h>\n\
    uint64_t sum_bytes(const uint8_t *p, size_t n) { uint64_t s = 0; for (size_t i = 0; i < n; i++) s += p[i]; return s; }\n";
const SUM_S: &str = "    .text\n    .p2align 4\n    .globl sum_bytes\n    .type sum_bytes, @function\nsum_bytes:\n    endbr64\n    testq %rsi, %rsi\n\
    je .L4\n    addq %rdi, %rsi\n    xorl %eax, %eax\n    .p2align 4,,10\n    .p2align 3\n.L3:\n\
    movzbl (%rdi), %edx\n    addq $1, %rdi\n    addq %rdx, %rax\n    cmpq %rsi, %rdi\n    jne .L3\n    ret\n\
    .p2align 4,,10\n    .p2align 3\n.L4:\n    xorl %eax, %eax\n    ret\n    .size sum_bytes, .-sum_bytes\n";
const BUGGY_SUM_C: &str = "#include <stdint.h>\n#include <stddef.h>\n\
    uint64_t sum_bytes(const uint8_t *p, size_t n) { uint64_t s = 0; for (size_t i = 0; i < n; i++) s += p[i + 1]; return s; }\n";
const BUGGY_SUM_S: &str = "    .text\n    .p2align 4\n    .globl sum_bytes\n    .type sum_bytes, @function\nsum_bytes:\n    endbr64\n    testq %rsi, %rsi\n\
    je .L4\n    addq $1, %rdi\n    xorl %eax, %eax\n    addq %rdi, %rsi\n    .p2align 4,,10\n    .p2align 3\n\
.L3:\n    movzbl (%rdi), %edx\n    addq $1, %rdi\n    addq %rdx, %rax\n    cmpq %rsi, %rdi\n    jne .L3\n\
    ret\n    .p2align 4,,10\n    .p2align 3\n.L4:\n    xorl %eax, %eax\n    ret\n\
    .size sum_bytes, .-sum_bytes\n";

fn gcc13_or_as(dir: &Path, stem: &str, source: &str, fallback: &str) -> PathBuf {
    let version = Command::new("gcc").arg("-dumpversion").output();
    if matches!(version, Ok(ref out) if out.status.success() && String::from_utf8_lossy(&out.stdout).starts_with("13")) {
        return compiled(dir, stem, source, fallback);
    }
    let object = dir.join(format!("{stem}.o"));
    let assembly = dir.join(format!("{stem}.s"));
    std::fs::write(&assembly, fallback).unwrap();
    let out = Command::new("as").arg(&assembly).arg("-o").arg(&object).output().unwrap();
    assert!(out.status.success(), "{}", text(&out));
    object
}

/// `object`'s `sum_bytes` lifted as the module `c_sum` into `dir`, and the
/// loop's proof beside it.
fn loop_modules(dir: &Path, object: &Path) -> PathBuf {
    std::fs::create_dir_all(dir).unwrap();
    let lifted = dir.join("c_sum.hthr");
    let out = heather(&["lift-obj", object.to_str().unwrap(), "sum_bytes", "--name", "c_sum", "-o", lifted.to_str().unwrap()]);
    assert!(out.status.success(), "{}", text(&out));
    let proof = dir.join("c_sum_mode1.hthr");
    std::fs::copy(root().join("crates/cli/tests/fixtures/lift_obj/c_sum_mode1.hthr"), &proof).unwrap();
    proof
}

#[test]
fn lift_obj_mode1_loop_meets_the_owned_fn() {
    let dir = scratch("loop");
    let object = gcc13_or_as(&dir, "sum", SUM_C, SUM_S);
    let good = dir.join("good");
    let proof = loop_modules(&good, &object);
    let paths = [MODE1_PATHS[0], MODE1_PATHS[1], MODE1_PATHS[2], good.to_str().unwrap()];
    let out = check_in(&paths, &[&proof]);
    assert!(out.status.success(), "{}", text(&out));

    // The negative control: the loop reading one byte on lifts, and its
    // encoder check holds, but the proof is refused, so its contract is
    // never stated.
    let buggy = gcc13_or_as(&dir, "sum_buggy", BUGGY_SUM_C, BUGGY_SUM_S);
    let bad = dir.join("buggy");
    let proof = loop_modules(&bad, &buggy);
    let out = check(&[&bad.join("c_sum.hthr")]);
    assert!(out.status.success(), "{}", text(&out));
    let paths = [MODE1_PATHS[0], MODE1_PATHS[1], MODE1_PATHS[2], bad.to_str().unwrap()];
    let out = check_in(&paths, &[&proof]);
    let said = text(&out);
    assert!(!out.status.success() && said.contains("unbound name `c_sum_returns`") && !said.contains("c_sum_lifted"), "{said}");
    std::fs::remove_dir_all(dir).unwrap();
}

/// A second loop, `memchr`'s shape (stage D3-loops): GCC rotates it and
/// enters it in the middle, with two exits and an indexed byte compare.
/// The buggy control keeps going while the byte *is* `c` (one byte differs:
/// JE for JNE at 0x1c). The fallbacks are GCC 13's bytes.
const FIND_C: &str = "#include <stdint.h>\n#include <stddef.h>\n\
    size_t first_index(const uint8_t *p, size_t n, uint8_t c) { size_t i = 0; while (i < n && p[i] != c) i++; return i; }\n";
const FIND_S: &str = "    .text\n    .p2align 4\n    .globl first_index\n    .type first_index, @function\nfirst_index:\n    endbr64\n    movq %rsi, %rax\n\
    xorl %ecx, %ecx\n    testq %rsi, %rsi\n    jne .L11\n    ret\n    .p2align 4,,10\n    .p2align 3\n\
.L13:\n    addq $1, %rcx\n    cmpq %rcx, %rax\n    je .L12\n.L11:\n    cmpb %dl, (%rdi,%rcx)\n    jne .L13\n\
    movq %rcx, %rax\n.L12:\n    ret\n    .size first_index, .-first_index\n";
const BUGGY_FIND_C: &str = "#include <stdint.h>\n#include <stddef.h>\n\
    size_t first_index(const uint8_t *p, size_t n, uint8_t c) { size_t i = 0; while (i < n && p[i] == c) i++; return i; }\n";
const BUGGY_FIND_S: &str = "    .text\n    .p2align 4\n    .globl first_index\n    .type first_index, @function\nfirst_index:\n    endbr64\n    movq %rsi, %rax\n\
    xorl %ecx, %ecx\n    testq %rsi, %rsi\n    jne .L11\n    ret\n    .p2align 4,,10\n    .p2align 3\n\
.L13:\n    addq $1, %rcx\n    cmpq %rcx, %rax\n    je .L12\n.L11:\n    cmpb %dl, (%rdi,%rcx)\n    je .L13\n\
    movq %rcx, %rax\n.L12:\n    ret\n    .size first_index, .-first_index\n";

/// `object`'s `first_index` lifted as the module `c_find` into `dir`, and
/// the loop's proof beside it.
fn find_modules(dir: &Path, object: &Path) -> PathBuf {
    std::fs::create_dir_all(dir).unwrap();
    let lifted = dir.join("c_find.hthr");
    let out = heather(&["lift-obj", object.to_str().unwrap(), "first_index", "--name", "c_find", "-o", lifted.to_str().unwrap()]);
    assert!(out.status.success(), "{}", text(&out));
    let proof = dir.join("c_find_mode1.hthr");
    std::fs::copy(root().join("crates/cli/tests/fixtures/lift_obj/c_find_mode1.hthr"), &proof).unwrap();
    proof
}

/// GCC's rotated byte search returns `examples/owned-native/dropin.hthr`'s
/// D0 `owned fn memchr8` over the span (`c_find_refines`, no axioms),
/// proved over x86_64_loop_runs's leaf layer; the same proof over the
/// inverted compare is refused at the item that differs.
#[test]
fn lift_obj_mode1_second_loop_meets_memchr8() {
    let dir = scratch("find");
    let object = gcc13_or_as(&dir, "find", FIND_C, FIND_S);
    let good = dir.join("good");
    let proof = find_modules(&good, &object);
    let paths = [MODE1_PATHS[0], MODE1_PATHS[1], MODE1_PATHS[2], good.to_str().unwrap()];
    let out = check_in(&paths, &[&proof]);
    assert!(out.status.success(), "{}", text(&out));

    // The negative control: it lifts and its encoder check holds, but the
    // proof is refused where it steps the JNE the object does not have, so
    // its contract is never stated.
    let buggy = gcc13_or_as(&dir, "find_buggy", BUGGY_FIND_C, BUGGY_FIND_S);
    let bad = dir.join("buggy");
    let proof = find_modules(&bad, &buggy);
    let out = check(&[&bad.join("c_find.hthr")]);
    assert!(out.status.success(), "{}", text(&out));
    let paths = [MODE1_PATHS[0], MODE1_PATHS[1], MODE1_PATHS[2], bad.to_str().unwrap()];
    let out = check_in(&paths, &[&proof]);
    let said = text(&out);
    assert!(!out.status.success() && said.contains("rejected `c_find_step`") && said.contains("JccShort(NE, 1)")
        && said.contains("unbound name `c_find_returns`") && !said.contains("c_find_lifted"), "{said}");
    std::fs::remove_dir_all(dir).unwrap();
}

/// `heather audit-obj` over a real multi-function `gcc -O2` object (and the
/// buggy search's): each function in exactly one class, lifting never
/// reported as verification, the gray census naming why, and the model's
/// boundary stated.
#[test]
fn audit_obj_separates_lifted_from_proved_and_names_the_gray() {
    let dir = scratch("audit");
    let fixtures = root().join("crates/cli/tests/fixtures/lift_obj");
    let source = std::fs::read_to_string(fixtures.join("audit.c")).unwrap();
    let fallback = std::fs::read_to_string(fixtures.join("audit_gcc13.s")).unwrap();
    let objects = dir.join("objects");
    std::fs::create_dir_all(&objects).unwrap();
    gcc13_or_as(&objects, "audit", &source, &fallback);
    gcc13_or_as(&objects, "find_buggy", BUGGY_FIND_C, BUGGY_FIND_S);
    let audit = |format: &[&str]| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_heather"));
        cmd.current_dir(root()).arg("audit-obj").arg(&objects).arg("--proofs").arg(&fixtures).args(format)
            .args(heather_cli::showcase::native_image_args());
        cmd.output().unwrap()
    };
    let out = audit(&[]);
    let said = text(&out);
    assert!(out.status.success(), "{said}");
    let row = |object: &str, symbol: &str| -> String {
        let section = said.split("\n\n").find(|s| s.contains(&format!("{object} (sha256"))).unwrap_or_else(|| panic!("{object}:\n{said}"));
        section.lines().find(|l| l.split_whitespace().next() == Some(symbol)).unwrap_or_else(|| panic!("{symbol}:\n{said}")).to_string()
    };
    // Proved only where a proof module checked with --deny-axioms over these bytes.
    for (symbol, contract) in [("sum_bytes", "c_sum_refines"), ("first_index", "c_find_refines")] {
        let r = row("audit.o", symbol);
        assert!(r.contains("PROVED DROP-IN") && r.contains(contract), "{r}");
    }
    // Lifted is bytes only, and says so.
    for symbol in ["mix", "max_u64", "helper"] {
        let r = row("audit.o", symbol);
        assert!(r.contains("LIFTED (bytes only)") && r.contains("no functional contract proved") && !r.contains("PROVED"), "{r}");
    }
    // The buggy search lifts; its declared proof is refused, so it stays lifted.
    let r = row("find_buggy.o", "first_index");
    assert!(r.contains("LIFTED (bytes only)") && r.contains("proof `c_find_refines` refused by the kernel") && !r.contains("PROVED"), "{r}");
    // Gray, with the reason.
    for (symbol, needle) in [
        ("scale", "abi-sse"),
        ("call_strlen", "relocation at 0x9: R_X86_64_PLT32"),
        ("call_strlen", "`strlen`"),
        ("uses_helper", "external-jump at 0x4: CALL outside the symbol"),
        ("keep_regs", "IMUL r, r/m [0f af]"),
        ("classify", "R_X86_64_PC32"),
        ("classify", "`.rodata`"),
    ] {
        let r = row("audit.o", symbol);
        assert!(r.contains("GRAY") && r.contains(needle), "{needle}: {r}");
    }
    assert!(said.contains("Summary: 2 proved drop-in, 4 lifted (bytes only), 5 gray"), "{said}");
    let census = said.split("Gray census").nth(1).unwrap_or_else(|| panic!("{said}"));
    for needle in ["abi-stack-frame", "ADD/SUB RSP, imm (a stack frame) [83] — call_strlen", "relocation", "external-jump", "IMUL r, r/m [0f af] — keep_regs"] {
        assert!(census.contains(needle), "{needle}:\n{census}");
    }
    let boundary = said.split("Model & trust boundary").nth(1).unwrap_or_else(|| panic!("{said}"));
    for needle in ["16-byte RSP alignment", "red zone", "XMM", "x86-TSO", "Not modelled: relocations", "C ABI shim", "Lifted means", "Proved means",
        "not stated as one theorem"] {
        assert!(boundary.contains(needle), "{needle}:\n{boundary}");
    }

    // The JSON and TSV say the same.
    let out = audit(&["--json"]);
    let json = text(&out);
    assert!(out.status.success(), "{json}");
    assert_eq!(json.matches("\"status\": \"proved\"").count(), 2, "{json}");
    assert_eq!(json.matches("\"status\": \"gray\"").count(), 5, "{json}");
    assert!(json.contains("\"holds\": false") && json.contains("\"boundary\": {") && json.contains("\"kernel_checked\": true"), "{json}");
    let out = audit(&["--tsv"]);
    let tsv = text(&out);
    assert!(out.status.success(), "{tsv}");
    assert!(tsv.lines().any(|l| l.contains("\tfirst_index\t34\tproved\t")) && tsv.lines().any(|l| l.contains("\tscale\t9\tgray\tabi-sse\t")), "{tsv}");

    // Without the kernel nothing is lifted or proved.
    let out = Command::new(env!("CARGO_BIN_EXE_heather")).current_dir(root()).args(["audit-obj", "--no-check", "--proofs"]).arg(&fixtures).arg(&objects)
        .output().unwrap();
    let said = text(&out);
    assert!(out.status.success() && !said.contains("PROVED DROP-IN") && !said.contains("LIFTED (bytes only)") && said.contains("DECODED (not checked)"), "{said}");
    std::fs::remove_dir_all(dir).unwrap();
}

/// A third loop, `strlen` (stage D3-loops, the walk tactic): GCC rotates it,
/// with one exit for the empty string and a pointer walk, and its proof
/// (crates/cli/tests/fixtures/lift_obj/c_strlen_mode1.hthr) names no
/// program position: `x86_64_walk`'s tactics find each item by its offset.
/// The buggy control stops at `'\n'`, not at the zero (two bytes differ: the
/// immediates of both CMPs). The fallbacks are GCC 13's bytes.
const STRLEN_C: &str = "#include <stddef.h>\n\
    size_t k_strlen(const char *s) { const char *p = s; while (*p) p++; return p - s; }\n";
const STRLEN_S: &str = "    .text\n    .p2align 4\n    .globl k_strlen\n    .type k_strlen, @function\nk_strlen:\n    endbr64\n    cmpb $0, (%rdi)\n    je .L4\n\
    movq %rdi, %rax\n    .p2align 4,,10\n    .p2align 3\n.L3:\n    addq $1, %rax\n    cmpb $0, (%rax)\n    jne .L3\n\
    subq %rdi, %rax\n    ret\n    .p2align 4,,10\n    .p2align 3\n.L4:\n    xorl %eax, %eax\n    ret\n    .size k_strlen, .-k_strlen\n";
const BUGGY_STRLEN_C: &str = "#include <stddef.h>\n\
    size_t k_strlen(const char *s) { const char *p = s; while (*p != '\\n') p++; return p - s; }\n";
const BUGGY_STRLEN_S: &str = "    .text\n    .p2align 4\n    .globl k_strlen\n    .type k_strlen, @function\nk_strlen:\n    endbr64\n    cmpb $10, (%rdi)\n    je .L4\n\
    movq %rdi, %rax\n    .p2align 4,,10\n    .p2align 3\n.L3:\n    addq $1, %rax\n    cmpb $10, (%rax)\n    jne .L3\n\
    subq %rdi, %rax\n    ret\n    .p2align 4,,10\n    .p2align 3\n.L4:\n    xorl %eax, %eax\n    ret\n    .size k_strlen, .-k_strlen\n";

/// `object`'s `k_strlen` lifted as the module `c_strlen` into `dir`, and the
/// loop's proof beside it.
fn strlen_modules(dir: &Path, object: &Path) -> PathBuf {
    std::fs::create_dir_all(dir).unwrap();
    let lifted = dir.join("c_strlen.hthr");
    let out = heather(&["lift-obj", object.to_str().unwrap(), "k_strlen", "--name", "c_strlen", "-o", lifted.to_str().unwrap()]);
    assert!(out.status.success(), "{}", text(&out));
    let proof = dir.join("c_strlen_mode1.hthr");
    std::fs::copy(root().join("crates/cli/tests/fixtures/lift_obj/c_strlen_mode1.hthr"), &proof).unwrap();
    proof
}

/// GCC's `strlen` returns the D0 `owned fn memchr8`'s answer at the byte
/// zero (`c_strlen_refines`, no axioms), proved with the walk tactic; the
/// newline-terminated loop is refused at the compare that differs.
#[test]
fn lift_obj_mode1_third_loop_strlen_by_the_walk_tactic() {
    let dir = scratch("strlen");
    let object = gcc13_or_as(&dir, "strlen", STRLEN_C, STRLEN_S);
    let good = dir.join("good");
    let proof = strlen_modules(&good, &object);
    let paths = [MODE1_PATHS[0], MODE1_PATHS[1], MODE1_PATHS[2], good.to_str().unwrap()];
    let out = check_in(&paths, &[&proof]);
    assert!(out.status.success(), "{}", text(&out));

    // The negative control: it lifts and its encoder check holds, but the
    // walk's CMP step is refused (the flags are of `y - 10`, not `y - 0`),
    // so the contract is never stated.
    let buggy = gcc13_or_as(&dir, "strlen_buggy", BUGGY_STRLEN_C, BUGGY_STRLEN_S);
    let bad = dir.join("buggy");
    let proof = strlen_modules(&bad, &buggy);
    let out = check(&[&bad.join("c_strlen.hthr")]);
    assert!(out.status.success(), "{}", text(&out));
    let paths = [MODE1_PATHS[0], MODE1_PATHS[1], MODE1_PATHS[2], bad.to_str().unwrap()];
    let out = check_in(&paths, &[&proof]);
    let said = text(&out);
    assert!(!out.status.success() && said.contains("rejected `c_strlen_step`") && said.contains("CompareByteImm(AtBase(PRax), ofNat(10))")
        && said.contains("unbound name `c_strlen_returns`") && !said.contains("c_strlen_lifted"), "{said}");
    std::fs::remove_dir_all(dir).unwrap();
}

/// The D2c census (docs/native/verified-drop-in-equivalence-design.md
/// §6.1): `heather audit-obj --proofs` over 39 Linux-lib/-and-zlib-shaped
/// leaf routines from crates/cli/tests/fixtures/lift_obj/census.c (GCC 13's
/// code, census_gcc13.s, where GCC 13 is not installed), and the buggy
/// strlen beside it. Pins the census so a change in what lifts is seen.
#[test]
fn audit_obj_census_of_gcc_leaf_routines() {
    let dir = scratch("census");
    let fixtures = root().join("crates/cli/tests/fixtures/lift_obj");
    let source = std::fs::read_to_string(fixtures.join("census.c")).unwrap();
    let fallback = std::fs::read_to_string(fixtures.join("census_gcc13.s")).unwrap();
    let objects = dir.join("objects");
    std::fs::create_dir_all(&objects).unwrap();
    gcc13_or_as(&objects, "census", &source, &fallback);
    gcc13_or_as(&objects, "strlen_buggy", BUGGY_STRLEN_C, BUGGY_STRLEN_S);
    let out = Command::new(env!("CARGO_BIN_EXE_heather")).current_dir(root()).arg("audit-obj").arg(&objects).arg("--proofs").arg(&fixtures)
        .args(heather_cli::showcase::native_image_args()).output().unwrap();
    let said = text(&out);
    assert!(out.status.success(), "{said}");
    let row = |object: &str, symbol: &str| -> String {
        let section = said.split("\n\n").find(|s| s.contains(&format!("{object} (sha256"))).unwrap_or_else(|| panic!("{object}:\n{said}"));
        section.lines().find(|l| l.split_whitespace().next() == Some(symbol)).unwrap_or_else(|| panic!("{symbol}:\n{said}")).to_string()
    };
    // The real strlen is proved; the newline one lifts and its proof is refused.
    let r = row("census.o", "k_strlen");
    assert!(r.contains("PROVED DROP-IN") && r.contains("c_strlen_refines"), "{r}");
    let r = row("strlen_buggy.o", "k_strlen");
    assert!(r.contains("LIFTED (bytes only)") && r.contains("proof `c_strlen_refines` refused by the kernel") && !r.contains("PROVED"), "{r}");
    // Stage D2c's forms lift nine more of the census (9 lifted before it);
    // what they leave out stays gray, by its first refusal.
    for symbol in ["k_strchr", "k_strrchr", "k_strspn", "k_adler32", "k_crc32_le_bits", "k_jhash_mix", "k_fnv1a", "k_int_sqrt", "k_rol32"] {
        let r = row("census.o", symbol);
        assert!(r.contains("LIFTED (bytes only)"), "{r}");
    }
    for (symbol, why) in [("k_crc16_bits", "an operand-size prefix"), ("k_reverse_bytes", "[48 83 ee 01"), ("k_find_first_bit", "POPCNT/TZCNT/LZCNT"),
        ("k_memset", "R_X86_64_PLT32"), ("k_strcmp", "a byte CMP/TEST with a memory operand"), ("k_hex_to_bin", "LEA of an address")] {
        let r = row("census.o", symbol);
        assert!(r.contains("GRAY") && r.contains(why), "{r}");
    }
    assert!(said.contains("Summary: 1 proved drop-in, 18 lifted (bytes only), 21 gray"), "{said}");
    std::fs::remove_dir_all(dir).unwrap();
}
