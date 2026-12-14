# Heather `owned fn` linked_abi_demo::abi_opt_nz_first, compiled by `heather compile-owned` (bytes level: place, plan, Program::lower).
# The program's bytes are certified by abi_opt_nz_first_certificate.hthr; the System V shim around them is outside the proof.
# signature: abi_opt_nz_first(xs: &[u64], fallback: u64) -> u64
# C: uint64_t abi_opt_nz_first(const uint64_t *xs, uint64_t xs_len, uint64_t fallback);
# the shim clears the bits above a narrow word parameter, which System V leaves unspecified.
# stack: 312 bytes below the return address (the shim's 56 and the entry's room 256); the floor 1048576 bytes below the stack pointer; guarded calls: none
# precondition: closed (`linked_abi_demo_abi_opt_nz_first_pres_total`, `SpecTotal`): `spec_pres` holds at every argument list coded at the signature whose sequences' lengths fit a word
# abi: (&[Option<u64, niche=0>], Option<u64, niche=0>) -> Option<u64, niche=0>
	.intel_syntax noprefix
	.text
	.globl abi_opt_nz_first
	.type abi_opt_nz_first, @function
	.p2align 4
abi_opt_nz_first:
	push rbp
	push rbx
	push r12
	push r13
	push r14
	push r15
	movabs rax, 1048576
	mov rbp, rsp
	sub rbp, rax
	call .Labi_opt_nz_first_entry
	pop r15
	pop r14
	pop r13
	pop r12
	pop rbx
	pop rbp
	ret
	.p2align 4
.Labi_opt_nz_first_program:
.Labi_opt_nz_first_entry:
	.byte 0x48, 0x89, 0xf1, 0x41, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x49, 0x39, 0xc8, 0x73, 0x22, 0x48, 0x83
	.byte 0xc1, 0xff, 0x48, 0x39, 0xf1, 0x73, 0x06, 0x4c, 0x8b, 0x04, 0xcf, 0xeb, 0x06, 0x41, 0xb8, 0x00
	.byte 0x00, 0x00, 0x00, 0x49, 0x83, 0xf8, 0x00, 0x75, 0x02, 0xeb, 0x03, 0x4c, 0x89, 0xc2, 0xeb, 0xd3
	.byte 0x48, 0x89, 0xd0, 0xc3, 0x40, 0xb8, 0x00, 0x00, 0x00, 0x00, 0xc3
	.size abi_opt_nz_first, .-abi_opt_nz_first
	.att_syntax prefix
	.section .note.GNU-stack,"",@progbits
