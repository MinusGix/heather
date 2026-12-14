# Heather `owned fn` poly_containers_native::poly_opt_first_nz64, compiled by `heather compile-owned` (bytes level: place, plan, Program::lower).
# The program's bytes are certified by poly_opt_first_nz64_certificate.hthr; the System V shim around them is outside the proof.
# signature: poly_opt_first_nz64(xs: &[u64], fallback: u64) -> u64
# C: uint64_t poly_opt_first_nz64(const uint64_t *xs, uint64_t xs_len, uint64_t fallback);
# the shim clears the bits above a narrow word parameter, which System V leaves unspecified.
# stack: 400 bytes below the return address (the shim's 56 and the entry's room 344); the floor 1048576 bytes below the stack pointer; guarded calls: none
# precondition: closed (`poly_containers_native_poly_opt_first_nz64_pres_total`, `SpecTotal`): `spec_pres` holds at every argument list coded at the signature whose sequences' lengths fit a word
# abi: (&[Option<u64, niche=0>], Option<u64, niche=0>) -> Option<u64, niche=0>
	.intel_syntax noprefix
	.text
	.globl poly_opt_first_nz64
	.type poly_opt_first_nz64, @function
	.p2align 4
poly_opt_first_nz64:
	push rbp
	push rbx
	push r12
	push r13
	push r14
	push r15
	movabs rax, 1048576
	mov rbp, rsp
	sub rbp, rax
	call .Lpoly_opt_first_nz64_entry
	pop r15
	pop r14
	pop r13
	pop r12
	pop rbx
	pop rbp
	ret
	.p2align 4
.Lpoly_opt_first_nz64_program:
.Lpoly_opt_first_nz64_entry:
	.byte 0x48, 0x89, 0xf1, 0x41, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x41, 0xb9, 0x00, 0x00, 0x00, 0x00, 0xeb
	.byte 0x2a, 0x4e, 0x8b, 0x14, 0xc7, 0x49, 0x83, 0xf9, 0x00, 0x75, 0x1c, 0x49, 0x83, 0xfa, 0x00, 0x75
	.byte 0x08, 0x41, 0xba, 0x00, 0x00, 0x00, 0x00, 0xeb, 0x09, 0x4c, 0x89, 0xd2, 0x41, 0xba, 0x01, 0x00
	.byte 0x00, 0x00, 0x4d, 0x89, 0xd1, 0xeb, 0x00, 0x49, 0x83, 0xc0, 0x01, 0x49, 0x39, 0xc8, 0x72, 0xd1
	.byte 0x48, 0x89, 0xd0, 0xc3, 0x40, 0xb8, 0x00, 0x00, 0x00, 0x00, 0xc3
	.size poly_opt_first_nz64, .-poly_opt_first_nz64
	.att_syntax prefix
	.section .note.GNU-stack,"",@progbits
