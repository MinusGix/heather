# Heather `owned fn` poly_containers_native::poly_slot_add_i64, compiled by `heather compile-owned` (bytes level: place, plan, Program::lower).
# The program's bytes are certified by poly_slot_add_i64_certificate.hthr; the System V shim around them is outside the proof.
# signature: poly_slot_add_i64(s: &mut {u64, u64}, delta: u64) -> u64
# C: uint64_t poly_slot_add_i64(void *s, uint64_t delta);
# the shim clears the bits above a narrow word parameter, which System V leaves unspecified.
# stack: 104 bytes below the return address (the shim's 56 and the entry's room 48); the floor 1048576 bytes below the stack pointer; guarded calls: none
# precondition: closed (`poly_containers_native_poly_slot_add_i64_pres_total`, `SpecTotal`): `spec_pres` holds at every argument list coded at the signature whose sequences' lengths fit a word
# abi: (&mut {u64, i64}, i64) -> i64
	.intel_syntax noprefix
	.text
	.globl poly_slot_add_i64
	.type poly_slot_add_i64, @function
	.p2align 4
poly_slot_add_i64:
	push rbp
	push rbx
	push r12
	push r13
	push r14
	push r15
	movabs rax, 1048576
	mov rbp, rsp
	sub rbp, rax
	call .Lpoly_slot_add_i64_entry
	pop r15
	pop r14
	pop r13
	pop r12
	pop rbx
	pop rbp
	ret
	.p2align 4
.Lpoly_slot_add_i64_program:
.Lpoly_slot_add_i64_entry:
	.byte 0x48, 0x89, 0xf9, 0x48, 0x83, 0xc1, 0x08, 0x48, 0x8b, 0x09, 0x48, 0x01, 0xf1, 0x48, 0x83, 0xc7
	.byte 0x08, 0x48, 0x89, 0x0f, 0x48, 0x89, 0xc8, 0xc3
	.size poly_slot_add_i64, .-poly_slot_add_i64
	.att_syntax prefix
	.section .note.GNU-stack,"",@progbits
