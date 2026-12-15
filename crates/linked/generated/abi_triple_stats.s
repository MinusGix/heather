# Heather `owned fn` linked_abi_demo::abi_triple_stats, compiled by `heather compile-owned` (bytes level: place, plan, Program::lower).
# The program's bytes are certified by abi_triple_stats_certificate.hthr; the System V shim around them is outside the proof.
# signature: abi_triple_stats(xs: &[u64]) -> (u64, u64, u64)
# C: struct abi_triple_stats_answer { uint64_t w0, w1, w2; } abi_triple_stats(const uint64_t *xs, uint64_t xs_len);
# the shim clears the bits above a narrow word parameter, which System V leaves unspecified.
# stack: 392 bytes below the return address (the shim's 24 and the entry's room 368); the floor 1048576 bytes below the stack pointer; guarded calls: none
# precondition: closed (`linked_abi_demo_abi_triple_stats_pres_total`, `SpecTotal`): `spec_pres` holds at every argument list coded at the signature whose sequences' lengths fit a word
	.intel_syntax noprefix
	.text
	.globl abi_triple_stats
	.type abi_triple_stats, @function
	.p2align 4
abi_triple_stats:
	push rbx
	push rdi
	mov rdi, rsi
	mov rsi, rdx
	call .Labi_triple_stats_entry
	mov rbx, qword ptr [rsp + 0]
	mov qword ptr [rbx + 0], rax
	mov qword ptr [rbx + 8], rdx
	mov qword ptr [rbx + 16], rcx
	mov rax, rbx
	add rsp, 8
	pop rbx
	ret
	.p2align 4
.Labi_triple_stats_program:
.Labi_triple_stats_entry:
	.byte 0x48, 0x85, 0xf6, 0x75, 0x0b, 0x48, 0x31, 0xc0, 0x48, 0x31, 0xd2, 0x48, 0x31, 0xc9, 0xeb, 0x47
	.byte 0x49, 0x89, 0xf8, 0x4d, 0x8b, 0x00, 0x48, 0x89, 0xf1, 0x4c, 0x89, 0xc2, 0x49, 0x89, 0xd1, 0x41
	.byte 0xba, 0x01, 0x00, 0x00, 0x00, 0xeb, 0x19, 0x4e, 0x8b, 0x1c, 0xd7, 0x4d, 0x39, 0xc3, 0x4d, 0x0f
	.byte 0x42, 0xc3, 0x4c, 0x39, 0xda, 0x49, 0x0f, 0x42, 0xd3, 0x4d, 0x01, 0xd9, 0x49, 0x83, 0xc2, 0x01
	.byte 0x49, 0x39, 0xca, 0x72, 0xe2, 0x4c, 0x89, 0xc6, 0x48, 0x89, 0xd1, 0x4d, 0x89, 0xc8, 0x48, 0x89
	.byte 0xf0, 0x48, 0x89, 0xca, 0x4c, 0x89, 0xc1, 0xc3, 0x48, 0x31, 0xc0, 0xc3
	.size abi_triple_stats, .-abi_triple_stats
	.att_syntax prefix
	.section .note.GNU-stack,"",@progbits
