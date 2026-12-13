# Heather `owned fn` owned_union_find_tests::uf_find, compiled by `heather compile-owned` (bytes level: place, plan, Program::lower).
# The program's bytes are certified by uf_find_certificate.hthr; the System V shim around them is outside the proof.
# signature: uf_find(parent: &mut [u64], n: u64, start: u64) -> u64
# C: uint64_t uf_find(uint64_t *parent, uint64_t parent_len, uint64_t n, uint64_t start);
# the shim clears the bits above a narrow word parameter, which System V leaves unspecified.
# stack: 424 bytes below the return address (the shim's 56 and the entry's room 368); the floor 1048576 bytes below the stack pointer; guarded calls: none
# precondition: closed (`owned_union_find_tests_uf_find_pres_total`, `SpecTotal`): `spec_pres` holds at every argument list coded at the signature whose sequences' lengths fit a word
	.intel_syntax noprefix
	.text
	.globl uf_find
	.type uf_find, @function
	.p2align 4
uf_find:
	push rbp
	push rbx
	push r12
	push r13
	push r14
	push r15
	movabs rax, 1048576
	mov rbp, rsp
	sub rbp, rax
	call .Luf_find_entry
	pop r15
	pop r14
	pop r13
	pop r12
	pop rbx
	pop rbp
	ret
	.p2align 4
.Luf_find_program:
.Luf_find_entry:
	.byte 0x41, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x49, 0x39, 0xd0, 0x73, 0x40, 0x48, 0x39, 0xf1, 0x73, 0x06
	.byte 0x4c, 0x8b, 0x04, 0xcf, 0xeb, 0x06, 0x41, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x49, 0x39, 0xc8, 0x75
	.byte 0x02, 0xeb, 0x28, 0x49, 0x39, 0xf0, 0x73, 0x06, 0x4e, 0x8b, 0x04, 0xc7, 0xeb, 0x06, 0x41, 0xb8
	.byte 0x00, 0x00, 0x00, 0x00, 0x48, 0x39, 0xf1, 0x73, 0x09, 0x4c, 0x8d, 0x0c, 0xcf, 0x4d, 0x89, 0x01
	.byte 0xeb, 0x00, 0x48, 0x83, 0xc2, 0xff, 0x4c, 0x89, 0xc1, 0xeb, 0xb5, 0x48, 0x89, 0xc8, 0xc3, 0x40
	.byte 0xb8, 0x00, 0x00, 0x00, 0x00, 0xc3
	.size uf_find, .-uf_find
	.att_syntax prefix
	.section .note.GNU-stack,"",@progbits
